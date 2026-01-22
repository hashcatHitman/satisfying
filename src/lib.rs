// SPDX-FileCopyrightText: Copyright © 2025 hashcatHitman
//
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! SAT solving!

#![expect(
    missing_docs,
    clippy::missing_panics_doc,
    clippy::panic,
    clippy::unwrap_used,
    reason = "todo"
)]
#![allow(clippy::missing_docs_in_private_items, reason = "todo")]

use core::fmt::{Display, Formatter, Result, Write as _};
use core::ops::{BitAnd, BitOr, Not};
use std::collections::HashSet;

/// An arbitrary boolean expression.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Expression {
    /// A variable of unknown value.
    Variable {
        /// Identifies this [`Expression::Variable`]. Any two
        /// [`Expression::Variable`]s with the same identifier are considered
        /// the same variable.
        identifier: char,
    },
    /// The logical AND of any two [`Expression`]s.
    And {
        /// The [`Expression`] on the lefthand side.
        left: Box<Self>,
        /// The [`Expression`] on the righthand side.
        right: Box<Self>,
    },
    /// The logical OR of any two [`Expression`]s.
    Or {
        /// The [`Expression`] on the lefthand side.
        left: Box<Self>,
        /// The [`Expression`] on the righthand side.
        right: Box<Self>,
    },
    /// The logical NOT of any [`Expression`].
    Not {
        /// The negated [`Expression`].
        negated: Box<Self>,
    },
    /// A constant, known to be `true` or `false`.
    Constant {
        /// The value of this [`Expression::Constant`].
        is_true: bool,
    },
}

impl Expression {
    /// Return the identifier of the first found free [`Expression::Variable`],
    /// if one exists. Otherwise, returns [`None`].
    fn first_free_variable(&self) -> Option<char> {
        match *self {
            Self::Variable { identifier } => Some(identifier),
            Self::And {
                ref left,
                ref right,
            }
            | Self::Or {
                ref left,
                ref right,
            } => left
                .first_free_variable()
                .map_or_else(|| right.first_free_variable(), Some),
            Self::Not { ref negated } => negated.first_free_variable(),
            Self::Constant { is_true: _ } => None,
        }
    }

    /// Replace every instance of the [`Expression::Variable`] of the given
    /// identifier with a [`Expression::Constant`] chosen by the given boolean
    /// value.
    fn guess_variable(&self, variable: char, value: bool) -> Self {
        match *self {
            Self::Variable { identifier } => {
                if identifier == variable {
                    Self::Constant { is_true: value }
                } else {
                    Self::Variable { identifier }
                }
            }
            Self::And {
                ref left,
                ref right,
            } => Self::And {
                left: Box::new(left.guess_variable(variable, value)),
                right: Box::new(right.guess_variable(variable, value)),
            },
            Self::Or {
                ref left,
                ref right,
            } => Self::Or {
                left: Box::new(left.guess_variable(variable, value)),
                right: Box::new(right.guess_variable(variable, value)),
            },
            Self::Not { ref negated } => Self::Not {
                negated: Box::new(negated.guess_variable(variable, value)),
            },
            Self::Constant { is_true } => Self::Constant { is_true },
        }
    }

    /// Simplifies the expression.
    ///
    /// Allegedly, if this doesn't return [`Expression::Constant`], it is
    /// guaranteed that there are no [`Expression::Constant`]s further down in
    /// the [`Expression`]. Furthermore, this invariant can apparently be
    /// encoded into Haskell's type system (and possibly Rust's as well). To be
    /// explored.
    fn simplify(self) -> Self {
        match self {
            // Already as simple as it gets.
            Self::Constant { is_true } => Self::Constant { is_true },
            Self::Variable { identifier } => Self::Variable { identifier },
            // Given "Not(expr)"...
            Self::Not { negated } => match *negated {
                // ...we can just negate the constant literal.
                Self::Constant { is_true } => {
                    Self::Constant { is_true: !is_true }
                }
                // ...can't do much here.
                expression @ (Self::Variable { identifier: _ }
                | Self::And { left: _, right: _ }
                | Self::Or { left: _, right: _ }
                | Self::Not { negated: _ }) => Self::Not {
                    negated: Box::new(expression),
                },
            },
            // Given "Or(left, right)"...
            Self::Or { left, right } => {
                match [left.simplify(), right.simplify()] {
                    // ...if a true literal is present, simplify to true.
                    [Self::Constant { is_true: true }, _]
                    | [_, Self::Constant { is_true: true }] => {
                        Self::Constant { is_true: true }
                    }
                    // ...if both sides are false literals, simplify to false.
                    [
                        Self::Constant { is_true: false },
                        Self::Constant { is_true: false },
                    ] => Self::Constant { is_true: false },
                    // ...if one side is a false literal and the other is some
                    // other kind of expression, simplify to that expression.
                    [Self::Constant { is_true: false }, expression]
                    | [expression, Self::Constant { is_true: false }] => {
                        expression
                    }
                    // ...can't do much here.
                    [left_simplified, right_simplified] => Self::Or {
                        left: Box::new(left_simplified),
                        right: Box::new(right_simplified),
                    },
                }
            }
            // Given "And(left, right)"...
            Self::And { left, right } => {
                match [left.simplify(), right.simplify()] {
                    // ...if a false literal is present, simplify to false.
                    [Self::Constant { is_true: false }, _]
                    | [_, Self::Constant { is_true: false }] => {
                        Self::Constant { is_true: false }
                    }
                    // ...if both sides are true literals, simplify to true.
                    [
                        Self::Constant { is_true: true },
                        Self::Constant { is_true: true },
                    ] => Self::Constant { is_true: true },
                    // ...if one side is a true literal and the other is some
                    // other kind of expression, simplify to that expression.
                    [Self::Constant { is_true: true }, expression]
                    | [expression, Self::Constant { is_true: true }] => {
                        expression
                    }
                    // ...can't do much here.
                    [left_simplified, right_simplified] => Self::And {
                        left: Box::new(left_simplified),
                        right: Box::new(right_simplified),
                    },
                }
            }
        }
    }

    /// Determines if this [`Expression`] is satisfiable using a depth first
    /// search backtracking approach.
    fn satisfiable(&self) -> bool {
        self.first_free_variable().map_or_else(
            || match *self {
                Self::Constant { is_true } => is_true,
                Self::Variable { identifier: _ }
                | Self::And { left: _, right: _ }
                | Self::Or { left: _, right: _ }
                | Self::Not { negated: _ } => panic!(
                    "An expression without a free variable wasn't a constant?!"
                ),
            },
            |var| {
                let true_guess = self.guess_variable(var, true).simplify();
                let false_guess = self.guess_variable(var, false).simplify();
                // Doing it like this actually gives me access to the solution
                // that satisfies the expression.
                //
                // ```rust
                // if true_guess.satisfiable() {
                //     println!("Var {var} is TRUE");
                //     true
                // } else if false_guess.satisfiable() {
                //     println!("Var {var} is FALSE");
                //     true
                // } else {
                //     false
                // }
                // ```
                //
                // Doing it like this is the "ideal" way until I determine a
                // nice way to have my cake and eat it too.
                //
                // ```rust
                // true_guess.satisfiable() || false_guess.satisfiable()
                // ```
                true_guess.satisfiable() || false_guess.satisfiable()
            },
        )
    }

    /// Determines if this [`Expression`] is satisfiable using the Davis–Putnam–
    /// Logemann–Loveland algorithm (DPLL).
    fn satisfiable_dpll(&self) -> bool {
        let expr: Self = self.clone().literal_elimination().unit_propagation();
        match expr.first_free_variable() {
            Some(var) => {
                let true_guess = expr.guess_variable(var, true).simplify();
                let false_guess = expr.guess_variable(var, false).simplify();
                if true_guess.satisfiable_dpll() {
                    // println!("WOWIE: {}", expr.guess_variable(var, true));
                    println!("Var {var} is TRUE");
                    true
                } else if false_guess.satisfiable_dpll() {
                    // println!("WOWIE: {}", expr.guess_variable(var, false));
                    println!("Var {var} is FALSE");
                    true
                } else {
                    false
                }
                // true_guess.satisfiable_dpll() || false_guess.satisfiable_dpll()
            }
            None => match expr.simplify() {
                Self::Constant { is_true } => is_true,
                Self::Variable { identifier: _ }
                | Self::And { left: _, right: _ }
                | Self::Or { left: _, right: _ }
                | Self::Not { negated: _ } => panic!(
                    "An expression without a free variable wasn't a constant?!"
                ),
            },
        }
    }

    /// Get rid of negations except on literals by using De Morgan's laws and
    /// removing double negations.
    fn fix_negations(self) -> Self {
        match self {
            Self::Not { negated } => match *negated {
                // Remove double negatives
                Self::Not { negated } => negated.fix_negations(),
                // De Morgan's Laws
                Self::And { left, right } => Self::Or {
                    left: Box::new(Self::Not { negated: left }.fix_negations()),
                    right: Box::new(
                        Self::Not { negated: right }.fix_negations(),
                    ),
                },
                // De Morgan's Laws
                Self::Or { left, right } => Self::And {
                    left: Box::new(Self::Not { negated: left }.fix_negations()),
                    right: Box::new(
                        Self::Not { negated: right }.fix_negations(),
                    ),
                },
                // Negate constant literal
                Self::Constant { is_true } => {
                    Self::Constant { is_true: !is_true }
                }
                // Recurse otherwise
                other @ Self::Variable { identifier: _ } => Self::Not {
                    negated: Box::new(other.fix_negations()),
                },
            },
            // Recurse otherwise
            Self::And { left, right } => Self::And {
                left: Box::new(left.fix_negations()),
                right: Box::new(right.fix_negations()),
            },
            // Recurse otherwise
            Self::Or { left, right } => Self::Or {
                left: Box::new(left.fix_negations()),
                right: Box::new(right.fix_negations()),
            },
            // Recurse otherwise
            other @ (Self::Variable { identifier: _ }
            | Self::Constant { is_true: _ }) => other,
        }
    }

    /// Distribute Or over And.
    fn distribute(self) -> Self {
        match self {
            Self::Or { left, right } => match (*left, *right) {
                // Distribute
                (other, Self::And { left, right })
                | (Self::And { left, right }, other) => Self::And {
                    left: Box::new(Self::Or {
                        left: Box::new(other.clone().distribute()),
                        right: Box::new(left.distribute()),
                    }),
                    right: Box::new(Self::Or {
                        left: Box::new(other.distribute()),
                        right: Box::new(right.distribute()),
                    }),
                },
                // Recurse otherwise
                (left, right) => Self::Or {
                    left: Box::new(left.distribute()),
                    right: Box::new(right.distribute()),
                },
            },
            // Recurse otherwise
            Self::And { left, right } => Self::And {
                left: Box::new(left.distribute()),
                right: Box::new(right.distribute()),
            },
            Self::Not { negated } => Self::Not {
                negated: Box::new(negated.distribute()),
            },
            other @ (Self::Variable { identifier: _ }
            | Self::Constant { is_true: _ }) => other,
        }
    }

    /// Convert this [`Expression`] to Conjuctive Normal Form (CNF). Supposedly,
    /// this is guaranteed.
    fn cnf(self) -> Self {
        let updated: Self = self.clone().fix_negations().distribute();
        if updated == self { self } else { updated.cnf() }
    }

    /// Returns a [`HashSet`] of the identifiers of all
    /// [`Expression::Variable`]s in this [`Expression`].
    fn literals(self) -> HashSet<char> {
        match self {
            Self::Variable { identifier } => {
                let mut set = HashSet::new();
                let _: bool = set.insert(identifier);
                set
            }
            Self::Not { negated } => negated.literals(),
            Self::And { left, right } | Self::Or { left, right } => {
                left.literals().union(&right.literals()).copied().collect()
            }

            Self::Constant { is_true: _ } => HashSet::new(),
        }
    }

    /// Determine and return the [`LiteralPolarity`] of the
    /// [`Expression::Variable`] associated with the given identifier.
    ///
    /// Returns [`None`] if the [`Expression::Variable`] does not appear in this
    /// [`Expression`].
    ///
    /// Assumes CNF.
    fn literal_polarity(
        &self,
        target_identifier: char,
    ) -> Option<LiteralPolarity> {
        match *self {
            // A pure variable means positive polarity.
            Self::Variable { identifier } => (identifier == target_identifier)
                .then_some(LiteralPolarity::Positive),
            Self::Not { ref negated } => match **negated {
                // A negated variable means negative polarity.
                Self::Variable { identifier } => (identifier
                    == target_identifier)
                    .then_some(LiteralPolarity::Negative),
                // A negated anything else means we aren't in CNF.
                Self::And { left: _, right: _ }
                | Self::Or { left: _, right: _ }
                | Self::Not { negated: _ }
                | Self::Constant { is_true: _ } => {
                    panic!(
                        "Tried to get literal polarity erroneously (not in CNF)"
                    )
                }
            },
            // For Ands and Ors, the polarity depends on the polarity of the
            // subexpressions.
            Self::And {
                ref left,
                ref right,
            }
            | Self::Or {
                ref left,
                ref right,
            } => match (
                left.literal_polarity(target_identifier),
                right.literal_polarity(target_identifier),
            ) {
                // None + None => None
                (None, None) => None,
                // Positive + (Positive | None) => Positive
                (
                    None | Some(LiteralPolarity::Positive),
                    Some(LiteralPolarity::Positive),
                )
                | (Some(LiteralPolarity::Positive), None) => {
                    Some(LiteralPolarity::Positive)
                }
                // Negative + (Negative | None) => Negative
                (
                    None | Some(LiteralPolarity::Negative),
                    Some(LiteralPolarity::Negative),
                )
                | (Some(LiteralPolarity::Negative), None) => {
                    Some(LiteralPolarity::Negative)
                }
                // Anything else is Mixed
                _ => Some(LiteralPolarity::Mixed),
            },
            Self::Constant { is_true: _ } => None,
        }
    }

    /// Eliminate [`Expression::Variable`]s with a [`LiteralPolarity::Positive`]
    /// or [`LiteralPolarity::Negative`] by replacing them with `true` or
    /// `false` [`Expression::Constant`]s, respectively.
    fn literal_elimination(self) -> Self {
        let mut temp = self.clone();
        for (var, assignment) in
            self.clone().literals().iter().filter_map(|identifier| {
                match self.literal_polarity(*identifier) {
                    Some(LiteralPolarity::Positive) => {
                        Some((*identifier, true))
                    }
                    Some(LiteralPolarity::Negative) => {
                        Some((*identifier, false))
                    }
                    _ => None,
                }
            })
        {
            temp = temp.guess_variable(var, assignment);
        }
        temp
    }

    /// Given a clause, determines if it is a unit clause. If it is, returns the
    /// [`Expression::Variable`]s identifier and a [`bool`] representing the
    /// polarity. Else, returns [`None`].
    fn unit_clause(&self) -> Option<(char, bool)> {
        match *self {
            Self::Variable { identifier } => Some((identifier, true)),
            Self::Not { ref negated } => match **negated {
                Self::Variable { identifier } => Some((identifier, false)),
                Self::And { left: _, right: _ }
                | Self::Or { left: _, right: _ }
                | Self::Not { negated: _ }
                | Self::Constant { is_true: _ } => None,
            },
            Self::And { left: _, right: _ }
            | Self::Or { left: _, right: _ }
            | Self::Constant { is_true: _ } => None,
        }
    }

    /// Reduce an [`Expression`] to a [`Vec`] of clauses.
    fn clauses(self) -> Vec<Self> {
        match self {
            Self::And { left, right } => {
                let mut x_clauses: Vec<Self> = left.clauses();
                let mut y_clauses: Vec<Self> = right.clauses();
                x_clauses.append(&mut y_clauses);
                x_clauses
            }
            Self::Variable { identifier: _ }
            | Self::Or { left: _, right: _ }
            | Self::Not { negated: _ }
            | Self::Constant { is_true: _ } => {
                let clauses: Vec<Self> = vec![self];
                clauses
            }
        }
    }

    /// Extract all unit clauses from a CNF [`Expression`].
    fn all_unit_clauses(self) -> Vec<(char, bool)> {
        let ret: Vec<(char, bool)> = self
            .clauses()
            .iter()
            .filter_map(Self::unit_clause)
            .collect();
        ret
    }

    /// Propagates the unit clauses.
    fn unit_propagation(self) -> Self {
        let mut temp = self.clone();

        for (var, ass) in self.all_unit_clauses() {
            temp = temp.guess_variable(var, ass);
        }
        temp
    }
}

impl Display for Expression {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match *self {
            Self::Variable { identifier } => f.write_char(identifier),
            Self::And {
                ref left,
                ref right,
            } => {
                f.write_char('(')?;
                left.fmt(f)?;
                f.write_str(" AND ")?;
                right.fmt(f)?;
                f.write_char(')')
            }
            Self::Or {
                ref left,
                ref right,
            } => {
                f.write_char('(')?;
                left.fmt(f)?;
                f.write_str(" OR ")?;
                right.fmt(f)?;
                f.write_char(')')
            }
            Self::Not { ref negated } => {
                f.write_char('!')?;
                negated.fmt(f)
            }
            Self::Constant { is_true } => is_true.fmt(f),
        }
    }
}

impl From<char> for Expression {
    fn from(value: char) -> Self {
        Self::Variable { identifier: value }
    }
}

impl From<bool> for Expression {
    fn from(value: bool) -> Self {
        Self::Constant { is_true: value }
    }
}

impl BitAnd for Expression {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self::Output {
        Self::And {
            left: Box::new(self),
            right: Box::new(rhs),
        }
    }
}

impl Not for Expression {
    type Output = Self;

    fn not(self) -> Self::Output {
        Self::Not {
            negated: Box::new(self),
        }
    }
}

impl BitOr for Expression {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        Self::Or {
            left: Box::new(self),
            right: Box::new(rhs),
        }
    }
}

/// [`LiteralPolarity`] has to do with how often a [`Expression::Variable`] is
/// negated.
enum LiteralPolarity {
    /// [`LiteralPolarity::Positive`] means the [`Expression::Variable`] is
    /// never negated.
    Positive,
    /// [`LiteralPolarity::Negative`] means the [`Expression::Variable`] is
    /// always negated.
    Negative,
    /// [`LiteralPolarity::Mixed`] means the [`Expression::Variable`] is both
    /// negated and not negated at times.
    Mixed,
}

pub fn solvetest() {
    let (left, right): (Expression, Expression) = (
        Expression::Constant { is_true: true },
        Expression::Constant { is_true: false },
    );
    let (res_l, res_r): (bool, bool) =
        (left.satisfiable(), right.satisfiable());
    println!("Test 1: ({left}, {right})");
    println!("Result: ({res_l}, {res_r})");
    assert!(res_l, "true wasn't satisfiable?!");
    assert!(!res_r, "false was satisfiable?!");

    let contradiction: Expression = Expression::And {
        left: Box::new(Expression::Variable { identifier: 'x' }),
        right: Box::new(Expression::Not {
            negated: Box::new(Expression::Variable { identifier: 'x' }),
        }),
    };
    let res_c: bool = contradiction.satisfiable();
    println!("Test 2: {contradiction}");
    println!("Result: {res_c}");
    assert!(!res_c, "a contradiction was satisfiable?!");

    let truism: Expression = Expression::Or {
        left: Box::new(Expression::Variable { identifier: 'x' }),
        right: Box::new(Expression::Not {
            negated: Box::new(Expression::Variable { identifier: 'x' }),
        }),
    };
    let res_t: bool = truism.satisfiable();
    println!("Test 3: {truism}");
    println!("Result: {res_t}");
    assert!(res_t, "a truism wasn't satisfiable?!");

    let before: Expression = Expression::Or {
        left: Box::new(Expression::Variable { identifier: 'a' }),
        right: Box::new(Expression::Not {
            negated: Box::new(Expression::And {
                left: Box::new(Expression::Variable { identifier: 'b' }),
                right: Box::new(Expression::Or {
                    left: Box::new(Expression::Variable { identifier: 'a' }),
                    right: Box::new(Expression::Variable { identifier: 'c' }),
                }),
            }),
        }),
    };
    println!("Test 4: {before}");
    let after: Expression = before.cnf();
    println!("Result: {after}");

    let before_litkill: Expression = Expression::And {
        left: Box::new(Expression::Or {
            left: Box::new(Expression::Variable { identifier: 'a' }),
            right: Box::new(Expression::Variable { identifier: 'b' }),
        }),
        right: Box::new(Expression::Or {
            left: Box::new(Expression::Variable { identifier: 'a' }),
            right: Box::new(Expression::Not {
                negated: Box::new(Expression::Variable { identifier: 'b' }),
            }),
        }),
    };
    println!("Test 5: {before_litkill}");
    let after_litkill: Expression = before_litkill.literal_elimination();
    println!("Result: {after_litkill}");

    let before_unit_prop: Expression = Expression::And {
        left: Box::new(Expression::Variable { identifier: 'a' }),
        right: Box::new(Expression::Or {
            left: Box::new(Expression::Variable { identifier: 'b' }),
            right: Box::new(Expression::Not {
                negated: Box::new(Expression::Variable { identifier: 'a' }),
            }),
        }),
    };
    println!("Test 6: {before_unit_prop}");
    let after_unit_prop: Expression = before_unit_prop.unit_propagation();
    println!("Result: {after_unit_prop}");

    let constraints: Expression = Store::constraints();
    println!("Test 7: {constraints}");
    let solvable: bool = constraints.satisfiable();
    println!("Result: {solvable}");

    let constraints_again: Expression = Store::constraints();
    println!("Test 8: {constraints_again}");
    let solvable_again: bool = constraints_again.satisfiable_dpll();
    println!("Result: {solvable_again}");

    let from_sat_game: Expression = sat_solving_game();
    println!("Test 9: {from_sat_game}");
    let winner: bool = from_sat_game.satisfiable();
    println!("Result: {winner}");
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Time {
    Morning,
    Evening,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Store {
    Walmart,
    HomeDepot,
    Costco,
}

impl Store {
    const fn availability(self) -> (Time, Option<Time>) {
        match self {
            Self::Walmart => (Time::Morning, None),
            Self::HomeDepot => (Time::Evening, None),
            Self::Costco => (Time::Morning, Some(Time::Evening)),
        }
    }

    const fn variable(self, time: Time) -> Expression {
        match (self, time) {
            (Self::Walmart, Time::Morning) => {
                Expression::Variable { identifier: 'a' }
            }
            (Self::Walmart, Time::Evening) => {
                Expression::Variable { identifier: 'b' }
            }
            (Self::HomeDepot, Time::Morning) => {
                Expression::Variable { identifier: 'c' }
            }
            (Self::HomeDepot, Time::Evening) => {
                Expression::Variable { identifier: 'd' }
            }
            (Self::Costco, Time::Morning) => {
                Expression::Variable { identifier: 'e' }
            }
            (Self::Costco, Time::Evening) => {
                Expression::Variable { identifier: 'f' }
            }
        }
    }

    fn visit_constraint(self, times: &[Time]) -> Expression {
        times
            .iter()
            .map(|time| self.variable(*time))
            .reduce(|acc, expr| Expression::Or {
                left: Box::new(acc),
                right: Box::new(expr),
            })
            .unwrap()
    }

    fn visit_all_constraint(stores: &[Self], times: &[Time]) -> Expression {
        stores
            .iter()
            .map(|store| store.visit_constraint(times))
            .reduce(|acc, expr| Expression::And {
                left: Box::new(acc),
                right: Box::new(expr),
            })
            .unwrap()
    }

    fn store_constraint(self, all_times: &[Time]) -> Expression {
        let fun: Vec<Expression> = all_times
            .iter()
            .filter_map(|time| self.time_constraint(*time))
            .collect();

        if fun.is_empty() {
            Expression::Constant { is_true: true }
        } else {
            fun.into_iter()
                .reduce(|acc, expr| Expression::And {
                    left: Box::new(acc),
                    right: Box::new(expr),
                })
                .unwrap()
        }
    }

    fn time_constraint(self, time: Time) -> Option<Expression> {
        match (self.availability(), time) {
            ((Time::Evening, _) | (_, Some(Time::Evening)), Time::Evening)
            | ((Time::Morning, _) | (_, Some(Time::Morning)), Time::Morning) => {
                None
            }
            _ => Some(Expression::Not {
                negated: Box::new(self.variable(time)),
            }),
        }
    }

    fn time_constraint_real(all_stores: &[Self], time: Time) -> Expression {
        all_stores
            .iter()
            .map(|expr| expr.choose_store(all_stores, time))
            .reduce(|acc, expr| Expression::Or {
                left: Box::new(acc),
                right: Box::new(expr),
            })
            .unwrap()
    }

    fn choose_store(self, all_stores: &[Self], time: Time) -> Expression {
        let mut allstoreset: HashSet<Self> = HashSet::new();
        allstoreset.extend(all_stores);
        let mut this_store_set = HashSet::new();
        let _: bool = this_store_set.insert(self);
        let diff = allstoreset.difference(&this_store_set);
        let no_others = diff
            .map(|store| Expression::Not {
                negated: Box::new(store.variable(time)),
            })
            .reduce(|acc, expr| Expression::And {
                left: Box::new(acc),
                right: Box::new(expr),
            })
            .unwrap();
        Expression::And {
            left: Box::new(self.variable(time)),
            right: Box::new(no_others),
        }
    }

    fn constraints() -> Expression {
        let stores = [Self::Costco, Self::HomeDepot, Self::Walmart];
        let times = [Time::Morning, Time::Evening];
        let v_all = Self::visit_all_constraint(&stores, &times);
        let [sr0, sr1, sr2] =
            stores.map(|store| store.store_constraint(&times));
        let [tr0, tr1] =
            times.map(|time| Self::time_constraint_real(&stores, time));
        [v_all, sr0, sr1, sr2, tr0, tr1]
            .into_iter()
            .reduce(|acc, expr| Expression::And {
                left: Box::new(acc),
                right: Box::new(expr),
            })
            .unwrap()
    }
}

fn sat_solving_game() -> Expression {
    let v1: Expression = '1'.into();
    let v2: Expression = '2'.into();
    let v3: Expression = '3'.into();
    let v4: Expression = '4'.into();
    let v5: Expression = '5'.into();
    let v6: Expression = '6'.into();
    let v7: Expression = '7'.into();
    let v8: Expression = '8'.into();
    let v9: Expression = '9'.into();

    let clause_0 = v1.clone() | v5.clone() | v4.clone();
    let clause_1 = v5.clone() | !v3.clone() | !v7.clone();
    let clause_2 = !v1.clone() | !v4.clone() | v5.clone();
    let clause_3 = v7.clone() | v9.clone() | v1;
    let clause_4 = !v2.clone() | v9.clone() | v4;
    let clause_5 = !v7.clone() | !v8.clone() | !v9.clone();
    let clause_6 = v9.clone() | v3.clone() | v8.clone();
    let clause_7 = v8 | !v6.clone() | !v7.clone();
    let clause_8 = v7 | !v9 | v5;
    let clause_9 = v3 | v2 | v6;

    clause_0
        & clause_1
        & clause_2
        & clause_3
        & clause_4
        & clause_5
        & clause_6
        & clause_7
        & clause_8
        & clause_9
}
