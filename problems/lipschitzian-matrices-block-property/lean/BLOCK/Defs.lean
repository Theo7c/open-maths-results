import Mathlib
/-! Definitions and statements for BLOCK ("Property (B) implies Lipschitzian").
Index sets are arbitrary finite types `ι` (the paper has `ι = {1,…,n}`). -/
namespace BLOCK
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block `A_γδ`. -/
abbrev blk (A : Matrix ι ι ℝ) (γ δ : Finset ι) : Matrix γ δ ℝ := A.submatrix (↑) (↑)

/-- The principal minor `det A_γγ` (it is `1` for `γ = ∅`). -/
def pminor (A : Matrix ι ι ℝ) (γ : Finset ι) : ℝ := (blk A γ γ).det

/-- `S(q,A)`: solutions of the linear complementarity problem. -/
def Sol (A : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {z | 0 ≤ z ∧ 0 ≤ A *ᵥ z + q ∧ (A *ᵥ z + q) ⬝ᵥ z = 0}

/-- `K(A)`: the `q` for which a solution exists. -/
def K (A : Matrix ι ι ℝ) : Set (ι → ℝ) := {q | (Sol A q).Nonempty}

/-- The Euclidean length. -/
noncomputable def len (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- Lipschitzian, with the Euclidean length. -/
def Lipschitzian (A : Matrix ι ι ℝ) : Prop :=
  ∃ lam : ℝ, ∀ p ∈ K A, ∀ q ∈ K A, ∀ z ∈ Sol A q, ∃ x ∈ Sol A p, len (z - x) ≤ lam * len (p - q)

/-- All principal minors are nonzero. -/
def Nondegenerate (A : Matrix ι ι ℝ) : Prop := ∀ γ, pminor A γ ≠ 0

/-- The principal pivot transform `℘_γ(A)`, in the paper's four blocks
(meaningful when `pminor A γ ≠ 0`). -/
noncomputable def ppt (A : Matrix ι ι ℝ) (γ : Finset ι) : Matrix ι ι ℝ := fun i j =>
  if hi : i ∈ γ then
    if hj : j ∈ γ then (blk A γ γ)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
    else (-((blk A γ γ)⁻¹ * blk A γ γᶜ)) ⟨i, hi⟩ ⟨j, Finset.mem_compl.2 hj⟩
  else
    if hj : j ∈ γ then (blk A γᶜ γ * (blk A γ γ)⁻¹) ⟨i, Finset.mem_compl.2 hi⟩ ⟨j, hj⟩
    else (blk A γᶜ γᶜ - blk A γᶜ γ * (blk A γ γ)⁻¹ * blk A γ γᶜ)
      ⟨i, Finset.mem_compl.2 hi⟩ ⟨j, Finset.mem_compl.2 hj⟩

/-- The principal submatrix of `M` on `S` is a negative N-matrix:
all entries and all (nonempty) principal minors are negative. -/
def IsNegN (M : Matrix ι ι ℝ) (S : Finset ι) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, M i j < 0) ∧ ∀ T ⊆ S, T.Nonempty → pminor M T < 0

/-- Property (B). A principal rearrangement into blocks `1,…,l,l+1` is a map `c` sending an index
to the number `some k` of its block, with `none` for the last block. -/
def PropertyB (A : Matrix ι ι ℝ) : Prop :=
  ∀ γ, pminor A γ ≠ 0 → ∃ (l : ℕ) (c : ι → Option (Fin l)),
    (∀ k, IsNegN (ppt A γ) (Finset.univ.filter fun i => c i = some k)) ∧
    (∀ i j k k', c i = some k → c j = some k' → k ≠ k' → ppt A γ i j = 0) ∧
    (∀ i, c i = none → 0 < ppt A γ i i)

/-- Property (B0). -/
def B0 (A : Matrix ι ι ℝ) : Prop :=
  Nondegenerate A ∧ ∀ γ i j, ppt A γ i i < 0 → ppt A γ j j < 0 → ppt A γ i j ≤ 0

/-- INS: the number of solutions is the same for every `q` in the interior of `K(A)`. -/
def INS (A : Matrix ι ι ℝ) : Prop :=
  ∀ p ∈ interior (K A), ∀ q ∈ interior (K A), (Sol A p).encard = (Sol A q).encard

/-- Section 0: (B) implies (B0). -/
def BImpliesB0 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), PropertyB A → B0 A

/-- The Theorem. -/
def MainTheorem : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), B0 A → Lipschitzian A

/-- The Corollary, without the property (B*), which the paper only cites. -/
def Equivalences : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
  [Lipschitzian A, Nondegenerate A ∧ INS A, PropertyB A, B0 A].TFAE

/-- Example 3.5 of the 1998 paper. -/
def ex35 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -2, -2; -2, -1, 1; 1, 0, 1]

def Example35 : Prop := PropertyB ex35 ∧ Lipschitzian ex35

/-! Sanity checks. -/
/-- For `A = (-1)`, `q = 1` has the two solutions `0` and `1`. -/
example : (fun _ => 0 : Fin 1 → ℝ) ∈ Sol !![-1] (fun _ => 1) ∧
    (fun _ => 1 : Fin 1 → ℝ) ∈ Sol !![-1] (fun _ => 1) := by
  constructor <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | (intro i; fin_cases i; simp [mulVec, dotProduct]) | simp [mulVec, dotProduct]
/-- For `A = (-1)`, `q = -1` has none. -/
example : (fun _ => -1 : Fin 1 → ℝ) ∉ K !![-1] := by
  rintro ⟨z, h0, h1, -⟩
  have a := h0 0
  have b := h1 0
  simp [mulVec, dotProduct] at a b
  linarith
end BLOCK
