import Mathlib

/-!
# Fredholm operators: `1 + (norm limit of finite rank)` has index 0

Abstract facts used for Corollary 7.2.  Only algebra and the Neumann series; no compact operators.
-/

open LinearMap

namespace AIM397.S78

/-- `1 + F` with `F` of finite rank has index 0. -/
lemma index_one_add {k M : Type*} [Field k] [AddCommGroup M] [Module k M] (F : M →ₗ[k] M)
    [FiniteDimensional k F.range] :
    FiniteDimensional k (LinearMap.id + F).ker ∧
      FiniteDimensional k (M ⧸ (LinearMap.id + F).range) ∧ (LinearMap.id + F).index = 0 := by
  have hq : FiniteDimensional k (M ⧸ F.ker) := F.quotKerEquivRange.symm.finiteDimensional
  have hk : (LinearMap.id + F).ker ≤ F.range := fun x hx => by
    have : x + F x = 0 := hx
    exact ⟨-x, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left this).symm⟩
  have h1 : FiniteDimensional k (LinearMap.id + F).ker := Submodule.finiteDimensional_of_le hk
  have hr : F.ker ≤ (LinearMap.id + F).range := fun x hx => by
    have : F x = 0 := hx
    exact ⟨x, by simp [this]⟩
  have h2 : FiniteDimensional k (M ⧸ (LinearMap.id + F).range) :=
    Module.Finite.of_surjective (Submodule.factor hr) (Submodule.factor_surjective hr)
  refine ⟨h1, h2, ?_⟩
  have e : (LinearMap.id + F) ∘ₗ F.ker.subtype = F.ker.subtype := by
    ext x; simp
  have h3 : FiniteDimensional k F.ker.subtype.ker := by
    rw [Submodule.ker_subtype]; infer_instance
  have h4 : FiniteDimensional k (M ⧸ F.ker.subtype.range) := by
    rw [Submodule.range_subtype]; exact hq
  have h := index_comp (f := F.ker.subtype) (LinearMap.id + F)
  rw [e] at h
  omega

section Approx

variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The bounded operators of finite rank. -/
def finRank : Submodule ℝ (V →L[ℝ] W) :=
  (LinearMap.finiteRange ℝ V W).comap (ContinuousLinearMap.coeLM ℝ)

variable {V W}

/-- A bounded operator that can be approximated in norm by operators of finite rank. -/
def Approx (A : V →L[ℝ] W) : Prop := A ∈ (finRank V W).topologicalClosure

lemma smulRight_mem (φ : V →L[ℝ] ℝ) (w : W) : φ.smulRight w ∈ finRank V W := by
  have : (φ.smulRight w).toLinearMap = (LinearMap.toSpanSingleton ℝ W w) ∘ₗ φ.toLinearMap := by
    ext x; simp
  have h2 : LinearMap.HasNoetherianRange (φ.smulRight w).toLinearMap := by
    rw [this]
    exact (LinearMap.HasNoetherianRange.of_isNoetherian_rng (f := φ.toLinearMap)).comp_left _
  exact h2

end Approx

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- If `A` is a norm limit of finite rank operators and `Q` is onto with finite-dimensional kernel,
then `Q(1+A)` is Fredholm of index `dim ker Q`. -/
theorem fredholm_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (Q : V →L[ℝ] W) (hQ : Function.Surjective Q) [FiniteDimensional ℝ Q.ker]
    {A : V →L[ℝ] V} (hA : Approx A) :
    (Q.comp (ContinuousLinearMap.id ℝ V + A)).IsFredholm ∧
      (Q.comp (ContinuousLinearMap.id ℝ V + A)).toLinearMap.index = Module.finrank ℝ Q.ker := by
  obtain ⟨F, hF, hd⟩ := Metric.mem_closure_iff.1 hA 1 one_pos
  have hFr : IsNoetherian ℝ F.toLinearMap.range := hF
  have hF : FiniteDimensional ℝ F.toLinearMap.range := inferInstance
  -- `1 + (A - F)` is invertible
  have hu : IsUnit (1 + (A - F) : V →L[ℝ] V) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -(A - F)) (by rwa [norm_neg, ← dist_eq_norm])
    rwa [sub_neg_eq_add] at this
  obtain ⟨u, hu⟩ := hu
  let e : V ≃L[ℝ] V := ContinuousLinearEquiv.unitsEquiv ℝ V u
  have he : ∀ x, e x = x + (A x - F x) := fun x => by
    change (u : V →L[ℝ] V) x = _
    rw [hu]; simp
  let G : V →L[ℝ] V := (e.symm : V →L[ℝ] V).comp F
  have hG : FiniteDimensional ℝ G.toLinearMap.range := by
    have : G.toLinearMap.range = F.toLinearMap.range.map (e.symm : V →L[ℝ] V).toLinearMap := by
      rw [← LinearMap.range_comp]; rfl
    rw [this]; infer_instance
  have hfac : ContinuousLinearMap.id ℝ V + A =
      (e : V →L[ℝ] V).comp (ContinuousLinearMap.id ℝ V + G) := by
    ext x
    have h1 : e (e.symm (F x)) = F x := e.apply_symm_apply _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_add, G, h1, he]
    abel
  obtain ⟨g1, g2, g3⟩ := index_one_add G.toLinearMap
  let P : V →L[ℝ] W := Q.comp (e : V →L[ℝ] V)
  have hP : Function.Surjective P := hQ.comp e.surjective
  have hker : P.toLinearMap.ker = Q.ker.comap (e : V →L[ℝ] V).toLinearMap := by
    ext x; rfl
  let ek : P.toLinearMap.ker ≃ₗ[ℝ] Q.ker :=
    LinearEquiv.ofBijective ((e : V →L[ℝ] V).toLinearMap.restrict (fun x hx => hx))
      ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun y =>
        ⟨⟨e.symm y, by
          change Q (e (e.symm y)) = 0
          rw [e.apply_symm_apply]; exact y.2⟩, Subtype.ext (e.apply_symm_apply _)⟩⟩
  have hPk : FiniteDimensional ℝ P.toLinearMap.ker := ek.symm.finiteDimensional
  have hPr : P.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 hP
  have hPc : FiniteDimensional ℝ (W ⧸ P.toLinearMap.range) := by
    rw [hPr]; infer_instance
  have hL : Q.comp (ContinuousLinearMap.id ℝ V + A) =
      P.comp (ContinuousLinearMap.id ℝ V + G) := by rw [hfac]; rfl
  rw [hL]
  have hind : (P.comp (ContinuousLinearMap.id ℝ V + G)).toLinearMap.index =
      Module.finrank ℝ Q.ker := by
    have h := index_comp (f := LinearMap.id + G.toLinearMap) P.toLinearMap
    rw [g3, add_zero, index_of_surjective hP, ek.finrank_eq] at h
    exact h
  refine ⟨?_, hind⟩
  have hPF : P.IsFredholm :=
    { isStrictMap := (P.isQuotientMap hP).isStrictMap
      isClosed_range := by rw [hPr]; exact isClosed_univ
      finite_ker := hPk
      finite_coker := hPc
      closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional _ }
  obtain ⟨v, hv1, hv2⟩ := hPF.exists_isQuasiInverse
  have hGn : LinearMap.HasNoetherianRange G.toLinearMap := by
    change IsNoetherian ℝ _; infer_instance
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := v) ⟨?_, ?_⟩
  · have h1 : LinearMap.HasNoetherianRange (v.toLinearMap ∘ₗ P.toLinearMap - LinearMap.id) :=
      LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.1 hv1
    have h2 := (h1.comp_right (LinearMap.id + G.toLinearMap)).add hGn
    refine LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.2 ?_
    have e : v.toLinearMap ∘ₗ (P.comp (ContinuousLinearMap.id ℝ V + G)).toLinearMap -
        LinearMap.id = (v.toLinearMap ∘ₗ P.toLinearMap - LinearMap.id) ∘ₗ
          (LinearMap.id + G.toLinearMap) + G.toLinearMap := by
      ext x
      change v (P (x + G x)) - x = (v (P (x + G x)) - (x + G x)) + G x
      abel
    rw [e]; exact h2
  · have h1 : LinearMap.HasNoetherianRange (P.toLinearMap ∘ₗ v.toLinearMap - LinearMap.id) :=
      LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.1 hv2
    have h2 := h1.add ((hGn.comp_left P.toLinearMap).comp_right v.toLinearMap)
    refine LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.2 ?_
    have e : (P.comp (ContinuousLinearMap.id ℝ V + G)).toLinearMap ∘ₗ v.toLinearMap -
        LinearMap.id = (P.toLinearMap ∘ₗ v.toLinearMap - LinearMap.id) +
          (P.toLinearMap ∘ₗ G.toLinearMap) ∘ₗ v.toLinearMap := by
      ext y
      change P (v y + G (v y)) - y = (P (v y) - y) + P (G (v y))
      rw [map_add]; abel
    rw [e]; exact h2

end AIM397.S78
