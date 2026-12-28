import Mathlib

/-!
# LPMEAN: definitions and target
Source: Jeong and Kim, arXiv 2307.15315v1, Section 1 and Remark 3.11. See `SOURCE-MAP.md`.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace LPMEAN

/-- Complex `m × m` matrices. -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- `A #_s B = A^{1/2} (A^{-1/2} B A^{-1/2})^s A^{1/2}`; real powers are those of the
continuous functional calculus. -/
noncomputable def geo {m : ℕ} (s : ℝ) (A B : Mat m) : Mat m :=
  A ^ (1 / 2 : ℝ) * (A ^ (-(1 / 2) : ℝ) * B * A ^ (-(1 / 2) : ℝ)) ^ s * A ^ (1 / 2 : ℝ)

/-- `X` is a positive definite solution of `X = ∑ w_j (X #_s B_j)`. -/
def IsMean {m n : ℕ} (s : ℝ) (w : Fin n → ℝ) (B : Fin n → Mat m) (X : Mat m) : Prop :=
  X.PosDef ∧ X = ∑ j, w j • geo s X (B j)

open Classical in
/-- The Lim-Palfia mean of order `s ∈ (0,1]`: the positive definite solution (its existence
and uniqueness are part of `Statement`); the junk value `0` if there were none. -/
noncomputable def posMean {m n : ℕ} (s : ℝ) (w : Fin n → ℝ) (B : Fin n → Mat m) : Mat m :=
  if h : ∃ X, IsMean s w B X then h.choose else 0

/-- `P_t(w; A)` for `t ∈ (0,1]`, and `P_t(w; A) = P_{-t}(w; A⁻¹)⁻¹` for `t ∈ [-1,0)`. -/
noncomputable def powerMean {m n : ℕ} (t : ℝ) (w : Fin n → ℝ) (A : Fin n → Mat m) : Mat m :=
  if 0 < t then posMean t w A else (posMean (-t) w fun j => (A j)⁻¹)⁻¹

open Classical in
/-- `eigDown X i` is the `(i+1)`-st largest eigenvalue, with multiplicity, of a Hermitian `X`. -/
noncomputable def eigDown {m : ℕ} (X : Mat m) (i : Fin m) : ℝ :=
  if h : X.IsHermitian then h.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) else 0

/-- Weak log-majorization `X ≺_{w log} Y`: products of the `k` largest eigenvalues, `k = 1..m`. -/
def WeakLogMaj {m : ℕ} (X Y : Mat m) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m →
    ∏ i with i.val < k, eigDown X i ≤ ∏ i with i.val < k, eigDown Y i

/-- The whole target. First part: the mean is well defined. Second part: Remark 3.11. -/
def Statement : Prop :=
  ∀ (m n : ℕ) (w : Fin n → ℝ) (A : Fin n → Mat m),
    (∀ j, 0 < w j) → ∑ j, w j = 1 → (∀ j, (A j).PosDef) →
    (∀ s : ℝ, 0 < s → s ≤ 1 → ∃! X, IsMean s w A X) ∧
    (∀ t p q : ℝ, -1 ≤ t → t < 0 → 0 < p → p ≤ q →
      (powerMean t w fun j => A j ^ p).PosDef ∧
      WeakLogMaj ((powerMean t w fun j => A j ^ q) ^ (1 / q))
        ((powerMean t w fun j => A j ^ p) ^ (1 / p)))

end LPMEAN
