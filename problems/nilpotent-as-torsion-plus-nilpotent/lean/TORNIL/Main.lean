import TORNIL.Nec
import TORNIL.CharP
import TORNIL.CharZero
import TORNIL.Assembly

/-! The positive answer to Open Question 2 of arXiv:2301.06106v2. -/

namespace TORNIL
open Module

universe u

theorem jcore_of_core {F : Type*} [Field F] (hF : Core F) : JCore F := by
  intro K r s hK hr h σ _ _ hs
  exact JZ_dec hF hK hr (by omega)

theorem jcore (F : Type u) [Field F] : JCore F := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with h | rfl
  · have := Fact.mk h
    have h1 : JCore (ZMod p) := jcore_of_core fun K r r1 b => core_charP p
    intro K r s hK hr h2 σ _ _ hs
    have h3 := (h1 K r s hK hr h2 σ hs).map (ZMod.castHom (dvd_refl p) F)
    rwa [JZ_map] at h3
  · have := CharP.charP_to_charZero F
    exact jcore_of_core fun K r r1 b => core_char0

theorem rank_iff (n k r : ℕ) (hk : 2 ≤ k) : (n : ℚ) / k ≤ r ↔ n ≤ k * r := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast Iff.rfl

/-- **Main theorem.** Open Question 2 of arXiv:2301.06106v2 has a positive answer, over every
field, for every `k ≥ 2` and every `n`. -/
theorem main : Statement.{u} := by
  intro F _ k hk n A hA
  rw [rank_iff n k _ hk]
  refine ⟨necessity A, fun h => ?_⟩
  let B := Pi.basisFun F (Fin n)
  have h1 : LinearMap.toMatrix B B (Matrix.toLin B B A) = A := LinearMap.toMatrix_toLin _ _ _
  rw [← h1, dec_iff]
  refine sufficiency (jcore F) hk _ ?_ ?_
  · obtain ⟨m, hm⟩ := hA
    refine ⟨m, ?_⟩
    rw [← Matrix.toLin_pow, hm, map_zero]
  · rw [← Matrix.rank_eq_finrank_range_toLin A B B, finrank_fin_fun]
    exact h

/-- Rank does not grow under a field extension. -/
lemma rank_map_le {F G : Type*} [Field F] [Field G] (φ : F →+* G) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : (A.map φ).rank ≤ A.rank := by
  let b := finBasis F (LinearMap.range A.mulVecLin)
  let B : Matrix (Fin n) (Fin A.rank) F := Matrix.of fun a i => (b i).1 a
  let C : Matrix (Fin A.rank) (Fin n) F := Matrix.of fun i j =>
    b.repr ⟨A.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩ i
  have h : A = B * C := by
    ext a j
    have h1 := congrArg (fun w : LinearMap.range A.mulVecLin => w.1 a)
      (b.sum_repr ⟨A.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at h1
    rw [Matrix.mul_apply, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, C, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rw [mul_comm]; rfl
  have h2 : A.map φ = B.map φ * C.map φ := by
    rw [← Matrix.map_mul, ← h]
  rw [h2]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Side result: rational entries. -/
theorem main_rational : RationalStatement.{u} := by
  intro F _ _ k hk n A hA hr
  have h1 : (n : ℚ) / k ≤ A.rank := hr.trans (by exact_mod_cast rank_map_le (algebraMap ℚ F) A)
  obtain ⟨T, N, h, ⟨s, hs, hT⟩, hN⟩ := (main ℚ k hk n A hA).2 h1
  refine ⟨T, N, ?_, ⟨s, hs, ?_⟩, ?_⟩
  · rw [h]; exact map_add (algebraMap ℚ F).mapMatrix T N
  · change (algebraMap ℚ F).mapMatrix T ^ s = 1
    rw [← map_pow, hT, map_one]
  · change (algebraMap ℚ F).mapMatrix N ^ k = 0
    rw [← map_pow, hN, map_zero]

/-- The hypotheses are satisfiable in the extreme case: `J₃ ⊕ 0₃` has rank at least `6 / 3`. -/
example : (6 : ℚ) / 3 ≤ A₀.rank := by
  have := (main ℚ 3 (by norm_num) 6 A₀ ⟨3, by decide +kernel⟩).1
    ⟨T₀, A₀ - T₀, by abel, ⟨6, by norm_num, by decide +kernel⟩, by decide +kernel⟩
  exact_mod_cast this

end TORNIL

#print axioms TORNIL.main
#print axioms TORNIL.main_rational
