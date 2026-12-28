import NEUMANN.Defs
import NEUMANN.AlgKey
import NEUMANN.AlgSol
/-! A symmetric domain gives a `Sys`; Lemmas 1-3 follow. -/
open MeasureTheory Set
open scoped Real ENNReal
namespace Neumann

/-- `C¹` functions on the plane. -/
def C1 : Submodule ℝ (ℂ → ℝ) where
  carrier := {u | ContDiff ℝ 1 u}
  add_mem' {u v} (h : ContDiff ℝ 1 u) (k : ContDiff ℝ 1 v) := (h.add k : ContDiff ℝ 1 (u + v))
  zero_mem' := (contDiff_const : ContDiff ℝ 1 fun _ : ℂ => (0:ℝ))
  smul_mem' c u (h : ContDiff ℝ 1 u) := (contDiff_const.mul h : ContDiff ℝ 1 fun z => c * u z)

lemma cd (u : C1) : ContDiff ℝ 1 u.1 := u.2

lemma grad_cont {u : ℂ → ℝ} (h : ContDiff ℝ 1 u) : Continuous (gradient u) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (h.continuous_fderiv one_ne_zero)

lemma grad_add {u v : ℂ → ℝ} (h : ContDiff ℝ 1 u) (k : ContDiff ℝ 1 v) (z : ℂ) :
    gradient (u + v) z = gradient u z + gradient v z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
    fderiv_add (h.differentiable one_ne_zero z) (k.differentiable one_ne_zero z)]; rfl

lemma grad_smul {u : ℂ → ℝ} (c : ℝ) (h : ContDiff ℝ 1 u) (z : ℂ) :
    gradient (c • u) z = c • gradient u z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left,
    fderiv_const_smul (h.differentiable one_ne_zero z)]; rfl

lemma grad_const (c : ℝ) (z : ℂ) : gradient (fun _ : ℂ => c) z = 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left]; simp

lemma grad_comp {u : ℂ → ℝ} (h : ContDiff ℝ 1 u) (σ : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) :
    gradient (u ∘ σ) z = σ.symm (gradient u (σ z)) := by
  refine ext_inner_right ℝ fun w => ?_
  have : inner ℝ (σ.symm (gradient u (σ z))) w = inner ℝ (gradient u (σ z)) (σ w) := by
    rw [← σ.inner_map_map, σ.apply_symm_apply]
  rw [this, inner_gradient_left, inner_gradient_left,
    fderiv_comp z (h.differentiable one_ne_zero _) σ.differentiableAt]
  have : fderiv ℝ σ z = (σ.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) := σ.toContinuousLinearEquiv.fderiv
  rw [this]; rfl

section
variable {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
include hb

lemma intOn {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

lemma intBd (hp : 0 < perimeter Ω) {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (frontier Ω) μH[1] := by
  have hK : IsCompact (frontier Ω) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Measure.integrableOn_of_bounded (ENNReal.toReal_pos_iff.1 hp).2.ne hf.aestronglyMeasurable
    ((ae_restrict_iff' hK.measurableSet).2 (.of_forall hC))
end

variable {Ω : Set ℂ} {σ : ℂ ≃ₗᵢ[ℝ] ℂ} (H : Symm Ω σ)
include H

lemma vol_inv (f : ℂ → ℝ) : ∫ z in Ω, f (σ z) = ∫ z in Ω, f z := by
  have h := σ.measurePreserving.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding f Ω
  have e : σ ⁻¹' Ω = Ω := by ext z; exact H.inv z
  rwa [e] at h

lemma bd_inv (f : ℂ → ℝ) : ∫ z in frontier Ω, f (σ z) ∂μH[1] = ∫ z in frontier Ω, f z ∂μH[1] := by
  have h := (σ.toIsometryEquiv.measurePreserving_hausdorffMeasure 1).setIntegral_preimage_emb
    σ.toHomeomorph.measurableEmbedding f (frontier Ω)
  have e : σ ⁻¹' Ω = Ω := by ext z; exact H.inv z
  have e2 : σ.toIsometryEquiv ⁻¹' frontier Ω = frontier Ω := by
    conv_rhs => rw [← e]
    exact σ.toHomeomorph.preimage_frontier Ω
  rwa [e2] at h

noncomputable def sys : Sys C1 where
  D := LinearMap.mk₂ ℝ (fun u v => dir Ω u.1 v.1)
    (fun u v w => by
      simp only [dir, Submodule.coe_add, grad_add (cd u) (cd v), inner_add_left]
      exact integral_add (intOn H.bdd ((grad_cont (cd u)).inner (grad_cont (cd w))))
        (intOn H.bdd ((grad_cont (cd v)).inner (grad_cont (cd w)))))
    (fun c u v => by
      simp only [dir, Submodule.coe_smul, grad_smul c (cd u), real_inner_smul_left, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun u v w => by
      simp only [dir, Submodule.coe_add, grad_add (cd v) (cd w), inner_add_right]
      exact integral_add (intOn H.bdd ((grad_cont (cd u)).inner (grad_cont (cd v))))
        (intOn H.bdd ((grad_cont (cd u)).inner (grad_cont (cd w)))))
    (fun c u v => by
      simp only [dir, Submodule.coe_smul, grad_smul c (cd v), real_inner_smul_right, smul_eq_mul]
      exact integral_const_mul _ _)
  M := LinearMap.mk₂ ℝ (fun u v => mass Ω u.1 v.1)
    (fun u v w => by
      simp only [mass, Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (intOn H.bdd ((cd u).continuous.mul (cd w).continuous))
        (intOn H.bdd ((cd v).continuous.mul (cd w).continuous)))
    (fun c u v => by
      simp only [mass, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun u v w => by
      simp only [mass, Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add (intOn H.bdd ((cd u).continuous.mul (cd v).continuous))
        (intOn H.bdd ((cd u).continuous.mul (cd w).continuous)))
    (fun c u v => by
      simp only [mass, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      exact integral_const_mul _ _)
  l :=
    { toFun := fun u => bdry Ω u.1
      map_add' := fun u v => integral_add (intBd H.bdd H.perim (cd u).continuous)
        (intBd H.bdd H.perim (cd v).continuous)
      map_smul' := fun c u => integral_const_mul _ _ }
  s :=
    { toFun := fun u => ⟨u.1 ∘ σ, (cd u).comp σ.contDiff⟩
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  e := ⟨fun _ => 1, (contDiff_const : ContDiff ℝ 1 fun _ : ℂ => (1:ℝ))⟩
  Dc u v := by simp only [LinearMap.mk₂_apply, dir, real_inner_comm]
  Mc u v := by simp only [LinearMap.mk₂_apply, mass, mul_comm]
  D0 u := integral_nonneg fun z => real_inner_self_nonneg
  M0 u := integral_nonneg fun z => mul_self_nonneg _
  ss u := Subtype.ext (funext fun z => congrArg u.1 (H.invol z))
  sD u v := by
    simp only [LinearMap.mk₂_apply, dir, LinearMap.coe_mk, AddHom.coe_mk, grad_comp (cd u), grad_comp (cd v),
      LinearIsometryEquiv.inner_map_map]
    exact vol_inv H fun z => inner ℝ (gradient u.1 z) (gradient v.1 z)
  sM u v := vol_inv H fun z => u.1 z * v.1 z
  sl u := bd_inv H u.1
  se := rfl
  De u := by simp [dir, grad_const]
  A := by
    have h1 : 0 < volume Ω := H.isOpen.measure_pos volume H.nonempty
    simpa [mass, Measure.real] using ENNReal.toReal_pos h1.ne' H.bdd.measure_lt_top.ne
  P := by simpa [bdry, perimeter, Measure.real] using H.perim

lemma sysA : (sys H).M (sys H).e (sys H).e = area Ω := by
  change mass Ω (fun _ => 1) (fun _ => 1) = _
  simp [mass, area, Measure.real]
lemma sysP : (sys H).l (sys H).e = perimeter Ω := by
  change bdry Ω (fun _ => 1) = _
  simp [bdry, perimeter, Measure.real]
lemma sysMe (u : C1) : (sys H).M u (sys H).e = ∫ z in Ω, u.1 z := by
  change mass Ω u.1 (fun _ => 1) = _
  simp [mass]
lemma sys_even (u : C1) : (sys H).s u = u ↔ ∀ z, u.1 (σ z) = u.1 z :=
  ⟨fun h z => congrFun (congrArg Subtype.val h) z, fun h => Subtype.ext (funext h)⟩

lemma sys_mu : (sys H).mu = muTwo Ω := by
  rw [Sys.mu, muTwo]; congr 1; ext q; constructor
  · rintro ⟨u, h0, h1, h2⟩; exact ⟨u.1, (cd u), by rwa [← sysMe H], h1, h2⟩
  · rintro ⟨u, hu, h0, h1, h2⟩; exact ⟨⟨u, hu⟩, by rwa [sysMe H], h1, h2⟩
lemma sys_ka : (sys H).ka = kappaOne Ω := by
  rw [Sys.ka, kappaOne]; congr 1; ext q; constructor
  · rintro ⟨u, h0, h1, h2⟩; exact ⟨u.1, (cd u), h0, h1, h2⟩
  · rintro ⟨u, hu, h0, h1, h2⟩; exact ⟨⟨u, hu⟩, h0, h1, h2⟩
lemma sys_m : (sys H).m = muEven Ω σ := by
  rw [Sys.m, muEven]; congr 1; ext q; constructor
  · rintro ⟨u, hs, h0, h1, h2⟩; exact ⟨u.1, (cd u), (sys_even H u).1 hs, by rwa [← sysMe H], h1, h2⟩
  · rintro ⟨u, hu, hs, h0, h1, h2⟩
    exact ⟨⟨u, hu⟩, (sys_even H _).2 hs, by rwa [sysMe H], h1, h2⟩

omit H in
/-- `F` as a single infimum, for `c > 0`; lower bounds. -/
lemma le_F {c : ℝ} (hc : 0 < c) (r : ℝ) : (r : EReal) ≤ F Ω σ c ↔
    ∀ z : ℂ → ℝ, ContDiff ℝ 1 z → (∀ x, z (σ x) = z x) → ∫ x in Ω, z x = 0 →
      r ≤ perimeter Ω ^ 2 / area Ω + c * (dir Ω z z - c * mass Ω z z + 2 * bdry Ω z) := by
  set Q := perimeter Ω ^ 2 / area Ω
  have h1 : (r : EReal) ≤ F Ω σ c ↔ (((r - Q) / c : ℝ) : EReal) ≤ g Ω σ c := by
    rw [F]
    induction g Ω σ c using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | coe x =>
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, div_le_iff₀ hc]
      constructor <;> intro h <;> linarith
  rw [h1, g, le_iInf₂_iff]
  constructor
  · intro h z hz hs h0
    have := h z ⟨hz, hs, h0⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hc] at this; linarith
  · rintro h z ⟨hz, hs, h0⟩
    have := h z hz hs h0
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hc]; linarith

omit H in
lemma F_le {c : ℝ} (hc : 0 < c) {z : ℂ → ℝ} (hz : ContDiff ℝ 1 z) (hs : ∀ x, z (σ x) = z x)
    (h0 : ∫ x in Ω, z x = 0) : F Ω σ c ≤
      ((perimeter Ω ^ 2 / area Ω + c * (dir Ω z z - c * mass Ω z z + 2 * bdry Ω z) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr => ?_
  by_contra h
  exact absurd ((le_F hc r).1 (not_le.1 h).le z hz hs h0) (not_le.2 (EReal.coe_lt_coe_iff.1 hr))
omit H

theorem lemma2 : Lemma2 := by
  intro Ω σ H h
  have k := (sys H).key (by rwa [sys_mu, sys_m])
  rw [sys_mu, sys_ka] at k
  rw [k, Sys.Fnn, sysA, sysP]
  have c0 : 0 ≤ muTwo Ω := sys_mu H ▸ (sys H).mu_nn
  rcases c0.eq_or_lt with h0 | h0
  · rw [← h0, F]
    have : 0 ≤ perimeter Ω ^ 2 / area Ω := div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    simp [this]
  · rw [← EReal.coe_zero, le_F h0]
    constructor
    · intro q z hz hs hm; exact q ⟨z, hz⟩ ((sys_even H _).2 hs) (by rwa [sysMe])
    · intro q z hs hm; exact q z.1 (cd z) ((sys_even H _).1 hs) (by rwa [← sysMe H])

theorem lemma1 : Lemma1 := by
  intro Ω σ H c u h0 hm hu
  obtain ⟨z, hs, hz, hv, hmin⟩ := (sys H).sol h0 (by rwa [sys_m]) (u := ⟨u, hu.1⟩) fun p => hu.2 p.1 p.2
  rw [sysA, sysP] at hv
  have hv' : c * bdry Ω u = perimeter Ω ^ 2 / area Ω +
    c * (dir Ω z.1 z.1 - c * mass Ω z.1 z.1 + 2 * bdry Ω z.1) := hv
  refine le_antisymm ((le_F h0 _).2 fun p hp hps hp0 => ?_) ?_
  · rw [hv']
    have := hmin ⟨p, hp⟩ ((sys_even H _).2 hps) (by rwa [sysMe])
    have := mul_le_mul_of_nonneg_left this h0.le
    exact add_le_add_right this _
  · rw [hv']; exact F_le h0 (cd z) ((sys_even H _).1 hs) (by rwa [← sysMe H])

theorem lemma3 : Lemma3 := by
  intro Ω σ H c φ h0 hm hφ hs h1
  set m := muEven Ω σ
  have hm0 : 0 < m - c := sub_pos.2 hm
  let f : C1 := ⟨φ, hφ.1⟩
  have hD : (sys H).D f f = m * (sys H).M f f := hφ.2.2 φ hφ.1
  have hM : (sys H).M f f = 1 := h1
  have he : (sys H).M f (sys H).e = 0 := by
    have : (sys H).D f (sys H).e = m * (sys H).M f (sys H).e := hφ.2.2 (fun _ => 1) contDiff_const
    rw [(sys H).Dc, (sys H).De] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (h0.trans hm).ne'
  set t : ℝ := -(bdry Ω φ / (m - c)) with ht
  have h2 := F_le (Ω := Ω) (σ := σ) h0 (z := (t • f).1) (cd (t • f)) (fun x => by simp [f, hs x])
    (by rw [← sysMe H, map_smul, LinearMap.smul_apply, he, smul_zero])
  refine h2.trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
  have e1 : dir Ω (t • f).1 (t • f).1 = t * (t * m) := by
    change (sys H).D (t • f) (t • f) = _
    simp [hD, hM]
  have e2 : mass Ω (t • f).1 (t • f).1 = t * t := by
    change (sys H).M (t • f) (t • f) = _
    simp [hM]
  have e3 : bdry Ω (t • f).1 = t * bdry Ω φ := by
    change (sys H).l (t • f) = _
    rw [map_smul]; rfl
  rw [e1, e2, e3, ht]; field_simp; ring

end Neumann
