import S78.Compact

/-!
# Sections 7 and 8, collected

NOT CERTIFIED.  `sec8` is in `Dense.lean`.  `sec7` is Corollary 7.2.
-/

open MeasureTheory Set

namespace AIM397.S78

open AIM397.Assembly

/-- Lemma 6.1 (the first half of `Sec6`), with the extra information that `A₀` is a norm limit of
finite rank operators. -/
theorem exists_Azero (h1 : Sec1Kernels) (h3 : Sec3) {δ : ℝ} (hδ : Admissible δ) :
    ∃ A₀ : X →L[ℝ] X, Approx A₀ ∧ ∀ T : X →L[ℝ] X, RepTB δ T →
      ∀ x : X, EqOn (toFun δ (T (A₀ x))) (TA (J (toFun δ x))) (Icc 0 1) := by
  have hm := (Kl_facts h1 h3 hδ).2.2.2.1
  refine ⟨Azero hδ.2.1 (ell hm), approx_Azero hδ.1 hδ.2.1 _, fun T hT x v hv => ?_⟩
  rw [← ev_apply hδ.2.1 hv]
  exact T_Azero h1 h3 hδ hm hT x hv

/-- **Corollary 7.2**, from `Sec1Kernels`, `Sec3` and `Sec4`. -/
theorem sec7 (h1 : Sec1Kernels) (h3 : Sec3) (h4 : Sec4) : Sec7 := by
  intro δ T L hδ hT hL
  have h := hδ.2.1
  obtain ⟨A₀, hA, hTA⟩ := exists_Azero h1 h3 hδ
  have hfin : FiniteDimensional ℝ T.ker := ((h4 δ hδ).2.1 T hT).1
  have hker : T.ker.mkQL.ker = T.ker := Submodule.ker_mkQ _
  have hfin' : FiniteDimensional ℝ T.ker.mkQL.ker := by rw [hker]; exact hfin
  have hLe : L = T.ker.mkQL.comp (ContinuousLinearMap.id ℝ X + A₀) := by
    refine ContinuousLinearMap.ext fun x => mk_eq_of_ev h hL (s := x + A₀ x) fun v hv => ?_
    rw [map_add, map_add, ev_apply h hv, ev_apply h hv, hT x hv, hTA T hT x hv, Lfun]
  obtain ⟨hF, hi⟩ := fredholm_comp T.ker.mkQL (Submodule.mkQ_surjective _) hA
  rw [← hLe] at hF hi
  refine ⟨hF, ?_⟩
  rw [LinearMap.index_eq_finrank_sub, hker] at hi
  exact hi

end AIM397.S78
