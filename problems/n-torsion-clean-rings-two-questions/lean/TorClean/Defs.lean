import Mathlib

/-! # n-torsion clean rings (Danchev–Matczuk, arXiv:1801.04182v1, Definition 1) -/

namespace TorClean

variable (R : Type*) [Ring R]

/-- Every element is an idempotent plus an element `v` with `v ^ n = 1`. -/
def CleanWith (n : ℕ) : Prop :=
  ∀ r : R, ∃ e v : R, e * e = e ∧ v ^ n = 1 ∧ r = e + v

/-- The same with `e` and `v` commuting. -/
def StronglyCleanWith (n : ℕ) : Prop :=
  ∀ r : R, ∃ e v : R, e * e = e ∧ v ^ n = 1 ∧ Commute e v ∧ r = e + v

/-- `R` is `n`-torsion clean: `n` is the smallest natural number (at least 1) that works. -/
def IsTorsionClean (n : ℕ) : Prop :=
  IsLeast {m | 0 < m ∧ CleanWith R m} n

/-- `R` is strongly `n`-torsion clean. -/
def IsStronglyTorsionClean (n : ℕ) : Prop :=
  IsLeast {m | 0 < m ∧ StronglyCleanWith R m} n

/-- `R` is strongly clean: every element is an idempotent plus a commuting unit. -/
def IsStronglyClean : Prop :=
  ∀ r : R, ∃ e : R, ∃ v : Rˣ, e * e = e ∧ Commute e (v : R) ∧ r = e + v

end TorClean
