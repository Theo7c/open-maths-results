import Mathlib

/-!
Open Question 2 of arXiv:2301.06106v2: a nilpotent `n × n` matrix over a field is the sum of a
torsion matrix and a matrix `N` with `N ^ k = 0` if and only if its rank is at least `n / k`.
-/

namespace TORNIL

universe u

/-- A torsion matrix: some positive power is the identity. -/
def IsTorsionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (T : Matrix ι ι F) : Prop :=
  ∃ s : ℕ, 0 < s ∧ T ^ s = 1

/-- `A` is the sum of a torsion matrix and a nilpotent matrix of index at most `k`. -/
def Decomposes {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (k : ℕ) (A : Matrix ι ι F) : Prop :=
  ∃ T N : Matrix ι ι F, A = T + N ∧ IsTorsionMatrix T ∧ N ^ k = 0

/-- The positive answer to Open Question 2, for every field. -/
def Statement : Prop :=
  ∀ (F : Type u) [Field F] (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    IsNilpotent A → (Decomposes k A ↔ (n : ℚ) / k ≤ A.rank)

/-- Side result: over a field of characteristic 0, a nilpotent matrix with rational entries
and rank at least `n / k` has a decomposition with rational entries. Nilpotent Jordan matrices are a special case. -/
def RationalStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 2 ≤ k →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), IsNilpotent A →
      (n : ℚ) / k ≤ (A.map (algebraMap ℚ F)).rank →
      ∃ T N : Matrix (Fin n) (Fin n) ℚ,
        A.map (algebraMap ℚ F) = T.map (algebraMap ℚ F) + N.map (algebraMap ℚ F) ∧
        IsTorsionMatrix (T.map (algebraMap ℚ F)) ∧ (N.map (algebraMap ℚ F)) ^ k = 0

/-! ### Small cases -/

/-- The zero matrix of positive size has no decomposition (rank `0 < n / k`). -/
example (k n : ℕ) : ¬ Decomposes k (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := by
  rintro ⟨T, N, h, ⟨s, _, hT⟩, hN⟩
  have hNT : N = -T := (neg_eq_of_add_eq_zero_right h.symm).symm
  have hu : IsUnit T := IsUnit.of_pow_eq_one hT (by omega)
  rw [hNT] at hN
  have := (hu.neg.pow k)
  rw [hN] at this
  exact not_isUnit_zero this

/-- One Jordan block of size 2, `k = 2`. -/
example : Decomposes 2 !![(0 : ℚ), 0; 1, 0] :=
  ⟨!![0, 1; 1, 0], !![0, -1; 0, 0], by decide +kernel, ⟨2, by norm_num, by decide +kernel⟩,
    by decide +kernel⟩

/-- `J₃ ⊕ 0₃` with `k = 3` (paper, section 5): rank `2 = 6 / 3`, the extreme case.
Basis order `x1, w12, w13, x2, w22, w23`; columns are images. -/
def A₀ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0,0,1,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 1,0,0,0,0,1; 0,0,0,0,0,0; 0,0,0,0,0,0]
def T₀ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0,0,1,0,0,0; 1,0,0,0,0,0; 0,1,0,0,0,0; 1,0,0,0,0,1; 0,0,0,-1,0,0; 0,0,0,0,1,0]

example : A₀ ^ 3 = 0 ∧ A₀ ^ 2 ≠ 0 := by decide +kernel
example : Decomposes 3 A₀ :=
  ⟨T₀, A₀ - T₀, by abel, ⟨6, by norm_num, by decide +kernel⟩, by decide +kernel⟩
/-- The same matrix also shows that the bound on `N` matters for this `T`. -/
example : (A₀ - T₀) ^ 2 ≠ 0 := by decide +kernel

end TORNIL
