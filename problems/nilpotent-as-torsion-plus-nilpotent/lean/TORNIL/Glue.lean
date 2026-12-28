import TORNIL.Model

/-! Decompositions pass through field maps, changes of basis and block sums. -/

namespace TORNIL
open Module Matrix

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : Type*} [Field F] [Field G]

lemma Decomposes.map {k : ℕ} {A : Matrix ι ι F} (h : Decomposes k A) (φ : F →+* G) :
    Decomposes k (A.map φ) := by
  obtain ⟨T, N, rfl, ⟨s, hs, hT⟩, hN⟩ := h
  refine ⟨φ.mapMatrix T, φ.mapMatrix N, ?_, ⟨s, hs, ?_⟩, ?_⟩
  · exact map_add φ.mapMatrix T N
  · rw [← map_pow, hT, map_one]
  · rw [← map_pow, hN, map_zero]

lemma JZ_map (φ : F →+* G) (r : ℕ) (σ : Type*) : (JZ F r σ).map φ = JZ G r σ := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [JZ, apply_ite φ]

/-- The same property for endomorphisms. -/
def DecE {V : Type*} [AddCommGroup V] [Module F V] (k : ℕ) (f : End F V) : Prop :=
  ∃ t n : End F V, f = t + n ∧ (∃ s : ℕ, 0 < s ∧ t ^ s = 1) ∧ n ^ k = 0

lemma dec_iff {V : Type*} [AddCommGroup V] [Module F V] (b : Basis ι F V) (k : ℕ) (f : End F V) :
    Decomposes k (LinearMap.toMatrix b b f) ↔ DecE k f := by
  let Φ := LinearMap.toMatrixAlgEquiv b
  have hΦ : LinearMap.toMatrix b b f = Φ f := rfl
  rw [hΦ]
  constructor
  · rintro ⟨T, N, h, ⟨s, hs, hT⟩, hN⟩
    refine ⟨Φ.symm T, Φ.symm N, ?_, ⟨s, hs, ?_⟩, ?_⟩
    · rw [← map_add, ← h, AlgEquiv.symm_apply_apply]
    · rw [← map_pow, hT, map_one]
    · rw [← map_pow, hN, map_zero]
  · rintro ⟨T, N, rfl, ⟨s, hs, hT⟩, hN⟩
    refine ⟨Φ T, Φ N, map_add _ _ _, ⟨s, hs, ?_⟩, ?_⟩
    · rw [← map_pow, hT, map_one]
    · rw [← map_pow, hN, map_zero]
end

lemma dec_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {F : Type*} [Field F] {k : ℕ}
    (M : ∀ i, Matrix (m i) (m i) F) (h : ∀ i, Decomposes k (M i)) :
    Decomposes k (blockDiagonal' M) := by
  choose T N h1 h2 h3 using h
  choose s hs hT using h2
  refine ⟨blockDiagonal' T, blockDiagonal' N, ?_, ⟨∏ i, s i, Finset.prod_pos fun i _ => hs i, ?_⟩, ?_⟩
  · rw [← blockDiagonal'_add]; congr 1; funext i; exact h1 i
  · rw [← blockDiagonal'_pow, ← blockDiagonal'_one]
    congr 1; funext i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    rw [Pi.pow_apply, hc, pow_mul, hT, one_pow]; rfl
  · rw [← blockDiagonal'_pow, ← blockDiagonal'_zero]
    congr 1; funext i; exact h3 i
end TORNIL
