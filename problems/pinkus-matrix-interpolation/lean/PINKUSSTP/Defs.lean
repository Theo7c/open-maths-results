import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
Pinkus's strictly totally positive (STP) interpolation conjecture
(A. Pinkus, Interpolation by matrices, ELA 11 (2004), Section 4): definitions.

That the conjecture fails was already known in other language (P. Galashin, 2017,
reported by Karp and Williams, arXiv:1608.08288; see also Mandelshtam-Pavlov-Pratt,
arXiv:2307.09603, and, by inference, P. Wu, arXiv:1803.06825).
-/

namespace PINKUSSTP

open Matrix

/-- Strictly totally positive: every minor is positive. -/
def IsSTP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (f : Fin r → Fin m) (g : Fin r → Fin n), StrictMono f → StrictMono g →
    0 < (A.submatrix f g).det

/-- `x` has `p` sign changes along some increasing choice of `p + 1` positions. -/
def Alternates {n : ℕ} (x : Fin n → ℝ) (p : ℕ) : Prop :=
  ∃ f : Fin (p + 1) → Fin n, StrictMono f ∧ ∀ i : Fin p, x (f i.castSucc) * x (f i.succ) < 0

/-- `S⁻(x)`: the number of sign changes of `x`, zero entries discarded. -/
noncomputable def Sminus {n : ℕ} (x : Fin n → ℝ) : ℕ := sSup {p | Alternates x p}

/-- `s` is a way of giving signs to the zeros of `w`. -/
def IsFilling {n : ℕ} (w s : Fin n → ℝ) : Prop :=
  (∀ i, s i ≠ 0) ∧ ∀ i, w i ≠ 0 → 0 < s i * w i

/-- `S⁺(w)`: the largest number of sign changes over all fillings, with `S⁺(0) = n`. -/
noncomputable def Splus {n : ℕ} (w : Fin n → ℝ) : ℕ := by
  classical
  exact if w = 0 then n else sSup {p | ∃ s, IsFilling w s ∧ Sminus s = p}

/-- `i` is the position of the first nonzero entry of `u`. -/
def IsFirst {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : Prop := u i ≠ 0 ∧ ∀ j < i, u j = 0

/-- `i` is the position of the last nonzero entry of `u`. -/
def IsLast {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : Prop := u i ≠ 0 ∧ ∀ j, i < j → u j = 0

/-- The end-sign rule of Theorem VD b): in every filling of `w` that attains `S⁺(w)`,
the first (last) sign is that of the first (last) nonzero entry of `u`. -/
def EndSigns {m n : ℕ} (w : Fin m → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ s, IsFilling w s → Sminus s = Splus w →
    (∀ a i, (∀ b : Fin m, a ≤ b) → IsFirst u i → 0 < s a * u i) ∧
    (∀ a i, (∀ b : Fin m, b ≤ a) → IsLast u i → 0 < s a * u i)

/-- Pinkus's condition (4.1), with the end-sign rule when equality occurs
(not imposed when the image vector is zero). -/
def Condition {m n k : ℕ} (x : Fin k → Fin n → ℝ) (y : Fin k → Fin m → ℝ) : Prop :=
  ∀ c : Fin k → ℝ, c ≠ 0 →
    Splus (∑ j, c j • y j) ≤ Sminus (∑ j, c j • x j) ∧
    (Splus (∑ j, c j • y j) = Sminus (∑ j, c j • x j) → ∑ j, c j • y j ≠ 0 →
      EndSigns (∑ j, c j • y j) (∑ j, c j • x j))

/-- Some `m × n` STP matrix `A` satisfies `A x_j = y_j` for every `j`. -/
def HasSTPInterpolant {m n k : ℕ} (x : Fin k → Fin n → ℝ) (y : Fin k → Fin m → ℝ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin n) ℝ, IsSTP A ∧ ∀ j, A *ᵥ x j = y j

/-- Sufficiency of the condition fails for sizes `(m, n, k)`. -/
def SufficiencyFails (m n k : ℕ) : Prop :=
  ∃ (x : Fin k → Fin n → ℝ) (y : Fin k → Fin m → ℝ),
    LinearIndependent ℝ x ∧ Condition x y ∧ ¬ HasSTPInterpolant x y

/-- The conjecture of Section 4: for independent `x_j` the condition is sufficient. -/
def PinkusSTPConjecture : Prop :=
  ∀ (m n k : ℕ) (x : Fin k → Fin n → ℝ) (y : Fin k → Fin m → ℝ),
    LinearIndependent ℝ x → Condition x y → HasSTPInterpolant x y

end PINKUSSTP
