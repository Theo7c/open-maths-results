import TORNIL.Defs

/-! Necessity: `A = T + N` with `T` invertible and `N ^ k = 0` gives `n ≤ k * rank A`. -/

namespace TORNIL
open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma finrank_ker_mul_le (g f : End F V) :
    finrank F (LinearMap.ker (g * f)) ≤ finrank F (LinearMap.ker f) + finrank F (LinearMap.ker g) := by
  set p := LinearMap.ker (g * f)
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  have h1 : finrank F (LinearMap.range (f.domRestrict p)) ≤ finrank F (LinearMap.ker g) := by
    apply Submodule.finrank_mono
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact hx
  have h2 : finrank F (LinearMap.ker (f.domRestrict p)) ≤ finrank F (LinearMap.ker f) := by
    let φ : LinearMap.ker (f.domRestrict p) →ₗ[F] LinearMap.ker f :=
      (p.subtype.comp (LinearMap.ker (f.domRestrict p)).subtype).codRestrict _ (fun x => x.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun x y hxy => ?_
    have := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext this)
  omega

lemma finrank_ker_pow_le (f : End F V) (k : ℕ) :
    finrank F (LinearMap.ker (f ^ k)) ≤ k * finrank F (LinearMap.ker f) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ]
    refine (finrank_ker_mul_le _ _).trans ?_
    rw [Nat.succ_mul]; omega

lemma necessity {k n : ℕ} (A : Matrix (Fin n) (Fin n) F) (h : Decomposes k A) :
    n ≤ k * A.rank := by
  obtain ⟨T, N, rfl, ⟨s, hs, hT⟩, hN⟩ := h
  have h1 := finrank_ker_pow_le (Matrix.toLin' N) k
  rw [← Matrix.toLin'_pow, hN, map_zero, LinearMap.ker_zero, finrank_top,
    finrank_fin_fun] at h1
  refine h1.trans (Nat.mul_le_mul_left k ?_)
  let φ : LinearMap.ker (Matrix.toLin' N) →ₗ[F] LinearMap.range (T + N).mulVecLin :=
    ((T + N).mulVecLin.comp (LinearMap.ker (Matrix.toLin' N)).subtype).codRestrict _
      (fun x => ⟨_, rfl⟩)
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hx⟩ h
  have hx' : N.mulVec x = 0 := by simpa using hx
  have h' : (T + N).mulVec x = 0 := congrArg Subtype.val h
  rw [Matrix.add_mulVec, hx', add_zero] at h'
  have : (T ^ s).mulVec x = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec, h', Matrix.mulVec_zero]
  rw [hT, Matrix.one_mulVec] at this
  exact Subtype.ext this
end TORNIL
