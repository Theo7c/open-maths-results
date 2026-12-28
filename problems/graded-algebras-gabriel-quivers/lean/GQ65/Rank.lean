import GQ65.Defs

/-! The polynomial family attached to a grading, and Lemma 1 in the form used:
an idempotent acting as the identity still does so after degeneration. -/

namespace GQ65
open Polynomial DirectSum

variable {k : Type*} [Field k] {C : Type*} [Ring C] [Algebra k C]
  (𝒞 : ℕ → Submodule k C) [GradedAlgebra 𝒞]

/-- `c ↦ Σ c_i X^i`. -/
noncomputable def theta : C →ₐ[k] C[X] :=
  (DirectSum.toAlgebra k (fun i => 𝒞 i)
    (fun i => ((Polynomial.monomial (R := C) i).restrictScalars k).comp (𝒞 i).subtype)
    (by simp)
    (fun {i j} a b => (Polynomial.monomial_mul_monomial i j (a : C) (b : C)).symm)).comp (decomposeAlgEquiv 𝒞).toAlgHom

theorem theta_of_mem {i : ℕ} {a : C} (ha : a ∈ 𝒞 i) : theta 𝒞 a = monomial i a := by
  have e : (decomposeAlgEquiv 𝒞).toAlgHom a = DirectSum.of (fun i => 𝒞 i) i ⟨a, ha⟩ :=
    decompose_of_mem 𝒞 ha
  rw [theta, AlgHom.comp_apply, e]
  exact DirectSum.toAddMonoid_of (β := fun i => 𝒞 i)
    (fun i => (((Polynomial.monomial (R := C) i).restrictScalars k).comp
      (𝒞 i).subtype).toAddMonoidHom) i ⟨a, ha⟩

theorem theta_coeff (a : C) (i : ℕ) : (theta 𝒞 a).coeff i = GradedAlgebra.proj 𝒞 i a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒞 with
  | zero => simp
  | homogeneous a =>
    rename_i j
    rw [theta_of_mem 𝒞 a.2, coeff_monomial]
    split_ifs with h
    · subst h; simp
    · exact (decompose_of_mem_ne 𝒞 a.2 h).symm
  | add a b ha hb => rw [map_add, coeff_add, ha, hb, map_add]

theorem theta_eval_one (a : C) : (theta 𝒞 a).eval 1 = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒞 with
  | zero => simp
  | homogeneous a => rw [theta_of_mem 𝒞 a.2]; simp
  | add a b ha hb => rw [map_add, eval_add, ha, hb]

/-- The projection to degree `0` as an algebra endomorphism. -/
noncomputable def P0 : C →ₐ[k] C :=
  { GradedRing.projZeroRingHom 𝒞 with
    commutes' := fun r => decompose_of_mem_same 𝒞 (SetLike.algebraMap_mem_graded 𝒞 r) }

theorem P0_apply (a : C) : P0 𝒞 a = GradedAlgebra.proj 𝒞 0 a := rfl

theorem P0_mem (a : C) : P0 𝒞 a ∈ 𝒞 0 := SetLike.coe_mem _

theorem P0_P0 (a : C) : P0 𝒞 (P0 𝒞 a) = P0 𝒞 a := decompose_of_mem_same 𝒞 (P0_mem 𝒞 a)

theorem mem_plus_iff (a : C) : a ∈ plus 𝒞 ↔ P0 𝒞 a = 0 := Iff.rfl

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem idem_degenerate (ρ : C →ₐ[k] Module.End k V) {e : C} (he : IsIdempotentElem e)
    (h1 : ρ e = 1) : ρ (P0 𝒞 e) = 1 := by
  classical
  let b := Module.finBasis k V
  let m : C →+* Matrix _ _ k :=
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ : C →ₐ[k] _).toRingHom
  have hm : ∀ c, m c = LinearMap.toMatrixAlgEquiv b (ρ c) := fun _ => rfl
  let d : k[X] := (m.polyToMatrix (theta 𝒞 e)).det
  have hd : IsIdempotentElem d := by
    have h2 : IsIdempotentElem (m.polyToMatrix (theta 𝒞 e)) :=
      (he.map (theta 𝒞)).map m.polyToMatrix
    unfold IsIdempotentElem at h2 ⊢
    rw [← Matrix.det_mul, h2]
  have hev : ∀ r : k, d.eval r =
      (((theta 𝒞 e).map m).eval (Matrix.scalar _ r)).det := by
    intro r
    rw [show d = (m.polyToMatrix (theta 𝒞 e)).det from rfl, eval_det]
    simp [RingHom.polyToMatrix]
  have e1 : d.eval 1 = 1 := by
    rw [hev, map_one, eval_one_map, theta_eval_one, hm, h1, map_one, Matrix.det_one]
  have hd1 : d = 1 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hd with h | h
    · rw [h] at e1; simp at e1
    · exact h
  have e0 : (m (P0 𝒞 e)).det = 1 := by
    have := hev 0
    have h0 : (theta 𝒞 e).eval 0 = P0 𝒞 e := by
      rw [← coeff_zero_eq_eval_zero, theta_coeff]; rfl
    rw [hd1, map_zero, eval_zero_map, h0] at this
    simpa using this.symm
  have hi : IsIdempotentElem (m (P0 𝒞 e)) := (he.map (P0 𝒞)).map m
  have hu : IsUnit (m (P0 𝒞 e)) := (Matrix.isUnit_iff_isUnit_det _).mpr (e0 ▸ isUnit_one)
  have : m (P0 𝒞 e) = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hi
  rw [hm] at this
  exact (LinearMap.toMatrixAlgEquiv b).injective (this.trans (map_one _).symm)

end GQ65
