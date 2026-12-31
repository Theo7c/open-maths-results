import NEUMANN.System
import ROBIN.Equal
/-! The quantities of the conjecture over the Sobolev space `H¹(Ω)`, with weak derivatives and boundary
traces, and their continuity under `H¹` convergence. `MemH1`, `weakDeriv`, `trace` are those of
`ROBIN/Sobolev.lean`. -/
open MeasureTheory Set Filter RobinDisc
open scoped Real ENNReal Topology
namespace Neumann

/-- The weak gradient as a vector field. -/
noncomputable def gradH (Ω : Set ℂ) (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (InnerProductSpace.toDual ℝ ℂ).symm (weakDeriv Ω u z)
/-- `∫_Ω ∇u·∇v` for `u, v ∈ H¹(Ω)`. -/
noncomputable def dirH (Ω : Set ℂ) (u v : ℂ → ℝ) : ℝ := ∫ z in Ω, inner ℝ (gradH Ω u z) (gradH Ω v z)
/-- `∫_{∂Ω} u` for `u ∈ H¹(Ω)`, by the trace and arclength. -/
noncomputable def bdryH (Ω : Set ℂ) (u : ℂ → ℝ) : ℝ := ∫ z in frontier Ω, trace Ω u z ∂μH[1]
/-- First nonzero Neumann eigenvalue, as the infimum of the Rayleigh quotient over mean zero `H¹(Ω)`. -/
noncomputable def muTwoH (Ω : Set ℂ) : ℝ :=
  sInf {q | ∃ u : ℂ → ℝ, MemH1 Ω u ∧ ∫ z in Ω, u z = 0 ∧ 0 < mass Ω u u ∧ q = dirH Ω u u / mass Ω u u}
/-- `κ₁`: the same infimum with zero boundary integral instead of zero mean. -/
noncomputable def kappaH (Ω : Set ℂ) : ℝ :=
  sInf {q | ∃ u : ℂ → ℝ, MemH1 Ω u ∧ bdryH Ω u = 0 ∧ 0 < mass Ω u u ∧ q = dirH Ω u u / mass Ω u u}
/-- Weak solution of `-Δu = cu` in `Ω`, `∂_ν u = -1` on `∂Ω`. -/
def IsSolH (Ω : Set ℂ) (c : ℝ) (u : ℂ → ℝ) : Prop :=
  MemH1 Ω u ∧ ∀ p : ℂ → ℝ, MemH1 Ω p → dirH Ω u p - c * mass Ω u p = -bdryH Ω p

/-- `L²` convergence of both factors gives convergence of the integral of the product. -/
lemma inner_tendsto {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f g : ℕ → X → F} {a b : X → F} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : ∀ n, MemLp (g n) 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (f n - a) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n - b) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (f n x) (g n x) ∂μ) atTop (𝓝 (∫ x, inner ℝ (a x) (b x) ∂μ)) := by
  have e : ∀ {p q : X → F} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ),
      ∫ x, inner ℝ (p x) (q x) ∂μ = inner ℝ (hp.toLp p) (hq.toLp q) := fun hp hq => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp.coeFn_toLp, hq.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  simp_rw [e (hf _) (hg _), e ha hb]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ ha).2 h1).inner
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg _ hb).2 h2)

lemma mul_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ} {a b : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (f n - a) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n - b) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, a x * b x ∂μ)) := by
  have := inner_tendsto hf hg ha hb h1 h2
  simpa [mul_comm] using this

lemma self_tendsto {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] (b : X → F) :
    Tendsto (fun _ : ℕ => eLpNorm (b - b) 2 μ) atTop (𝓝 0) := by
  simp only [sub_self, eLpNorm_zero]; exact tendsto_const_nhds

lemma int_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ}
    {a : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (ha : MemLp a 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (f n - a) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
  have := mul_tendsto hf (fun _ => memLp_const (1:ℝ)) ha (memLp_const (1:ℝ)) h1 (self_tendsto _)
  simpa using this

section
variable {Ω : Set ℂ} (hΩ : Dom Ω)
include hΩ

lemma dom_fin : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.bounded.measure_lt_top⟩

omit hΩ in
lemma grad_dual (u v : ℂ → ℝ) (z : ℂ) : ‖gradient u z - gradH Ω v z‖ = ‖fderiv ℝ u z - weakDeriv Ω v z‖ := by
  rw [gradH, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

omit hΩ in
lemma gradH_memLp {u : ℂ → ℝ} (hu : MemH1 Ω u) : MemLp (gradH Ω u) 2 (volume.restrict Ω) :=
  (weakDeriv_spec hu).1.of_le
    ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable
      (weakDeriv_spec hu).1.aestronglyMeasurable)
    (.of_forall fun z => by rw [gradH, LinearIsometryEquiv.norm_map])

lemma gradH_c1 {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : gradH Ω u =ᵐ[volume.restrict Ω] gradient u := by
  filter_upwards [c1_weakDeriv hΩ hu] with z hz
  rw [gradH, hz, gradient]

lemma dirH_c1 {u v : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) : dirH Ω u v = dir Ω u v := by
  refine integral_congr_ae ?_
  filter_upwards [gradH_c1 hΩ hu, gradH_c1 hΩ hv] with z h1 h2
  rw [h1, h2]
lemma bdryH_c1 {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : bdryH Ω u = bdry Ω u :=
  integral_congr_ae (c1_trace hΩ hu)

omit hΩ in
lemma grad_conv {u : ℂ → ℝ} {f : ℕ → ℂ → ℝ} (hu : MemH1 Ω u) (hf : ∀ n, ContDiff ℝ 1 (f n))
    (h : TendstoH1 Ω f u) :
    Tendsto (fun n => eLpNorm (gradient (f n) - gradH Ω u) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
  h.2.congr fun n => (eLpNorm_congr_norm_ae
    ((grad_cont (hf n)).aestronglyMeasurable.sub (gradH_memLp hu).aestronglyMeasurable)
    (((hf n).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
      (weakDeriv_spec hu).1.aestronglyMeasurable)
    (.of_forall fun z => grad_dual _ _ z)).symm

lemma dir_tendsto {u v : ℂ → ℝ} {f g : ℕ → ℂ → ℝ} (hu : MemH1 Ω u) (hv : MemH1 Ω v)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (h1 : TendstoH1 Ω f u) (h2 : TendstoH1 Ω g v) :
    Tendsto (fun n => dir Ω (f n) (g n)) atTop (𝓝 (dirH Ω u v)) := by
  exact inner_tendsto (fun n => cont_memLp hΩ (grad_cont (hf n))) (fun n => cont_memLp hΩ (grad_cont (hg n)))
    (gradH_memLp hu) (gradH_memLp hv) (grad_conv hu hf h1)
    (grad_conv hv hg h2)
lemma mass_tendsto {u v : ℂ → ℝ} {f g : ℕ → ℂ → ℝ} (hu : MemH1 Ω u) (hv : MemH1 Ω v)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (h1 : TendstoH1 Ω f u) (h2 : TendstoH1 Ω g v) :
    Tendsto (fun n => mass Ω (f n) (g n)) atTop (𝓝 (mass Ω u v)) :=
  mul_tendsto (fun n => cont_memLp hΩ (hf n).continuous) (fun n => cont_memLp hΩ (hg n).continuous)
    hu.1 hv.1 h1.1 h2.1
/-- The same with a fixed `H¹` function on the left. -/
lemma dirH_tendsto {u v : ℂ → ℝ} {g : ℕ → ℂ → ℝ} (hu : MemH1 Ω u) (hv : MemH1 Ω v)
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (h2 : TendstoH1 Ω g v) :
    Tendsto (fun n => dirH Ω u (g n)) atTop (𝓝 (dirH Ω u v)) := by
  refine inner_tendsto (fun _ => gradH_memLp hu) (fun n => gradH_memLp (c1_memH1 hΩ (hg n)))
    (gradH_memLp hu) (gradH_memLp hv) (self_tendsto _) ((grad_conv hv hg h2).congr fun n => ?_)
  exact eLpNorm_congr_ae ((gradH_c1 hΩ (hg n)).symm.sub .rfl)
lemma massH_tendsto {u v : ℂ → ℝ} {g : ℕ → ℂ → ℝ} (hu : MemH1 Ω u) (hv : MemH1 Ω v)
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (h2 : TendstoH1 Ω g v) :
    Tendsto (fun n => mass Ω u (g n)) atTop (𝓝 (mass Ω u v)) :=
  mul_tendsto (fun _ => hu.1) (fun n => cont_memLp hΩ (hg n).continuous) hu.1 hv.1 (self_tendsto _) h2.1
lemma mean_tendsto {u : ℂ → ℝ} {f : ℕ → ℂ → ℝ} (hu : MemH1 Ω u)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (h1 : TendstoH1 Ω f u) :
    Tendsto (fun n => ∫ z in Ω, f n z) atTop (𝓝 (∫ z in Ω, u z)) := by
  have := dom_fin hΩ
  exact int_tendsto (fun n => cont_memLp hΩ (hf n).continuous) hu.1 h1.1
lemma bdry_tendsto (hP : 0 < perimeter Ω) {u : ℂ → ℝ} {f : ℕ → ℂ → ℝ} (hu : MemH1 Ω u)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (h1 : TendstoH1 Ω f u) :
    Tendsto (fun n => bdry Ω (f n)) atTop (𝓝 (bdryH Ω u)) := by
  have : IsFiniteMeasure (μH[1].restrict (frontier Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (ENNReal.toReal_pos_iff.1 hP).2⟩
  have t := trace_spec hΩ hu
  exact int_tendsto (fun n => c1_memLp_bdry hΩ (hf n)) t.1 (t.tendsto hΩ hu hf h1)

lemma exists_c1 {u : ℂ → ℝ} (hu : MemH1 Ω u) : ∃ f : ℕ → C1, TendstoH1 Ω (fun n => (f n).1) u := by
  obtain ⟨φ, h, k⟩ := exists_smooth hΩ hu
  exact ⟨fun n => ⟨φ n, (h n).of_le one_le_inf⟩, k⟩

/-- `H¹(Ω)` is complete, in the form needed here. -/
lemma limit_H1 {f : ℕ → C1}
    (h1 : CauchySeq fun n => (cont_memLp hΩ (cd (f n)).continuous).toLp (f n).1)
    (h2 : CauchySeq fun n => (cont_memLp hΩ (grad_cont (cd (f n)))).toLp (gradient (f n).1)) :
    ∃ u, MemH1 Ω u ∧ TendstoH1 Ω (fun n => (f n).1) u := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h1
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete h2
  have mu := Lp.memLp u
  have mG := Lp.memLp G
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' ] at hu hG
  have hu' : Tendsto (fun n => eLpNorm ((f n).1 - ⇑u) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    hu.congr fun n => eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub .rfl)
  have hG' : Tendsto (fun n => eLpNorm (gradient (f n).1 - ⇑G) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    hG.congr fun n => eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub .rfl)
  set g : ℂ → ℂ →L[ℝ] ℝ := fun z => InnerProductSpace.toDual ℝ ℂ (G z) with hg
  have mg : MemLp g 2 (volume.restrict Ω) := mG.of_le
    ((InnerProductSpace.toDual ℝ ℂ).continuous.comp_aestronglyMeasurable mG.aestronglyMeasurable)
    (.of_forall fun z => by rw [hg]; simp only [LinearIsometryEquiv.norm_map]; rfl)
  have hw : IsWeakDeriv Ω u g := fun φ hφ hc hs v => by
    have cφ := hφ.continuous
    have cd' : Continuous fun z => fderiv ℝ φ z v :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have t1 := mul_tendsto (fun n => cont_memLp hΩ (cd (f n)).continuous) (fun _ => cont_memLp hΩ cd')
      mu (cont_memLp hΩ cd') hu' (self_tendsto _)
    have cv : Continuous fun z => φ z • v := cφ.smul continuous_const
    have t2 := inner_tendsto (fun n => cont_memLp hΩ (grad_cont (cd (f n)))) (fun _ => cont_memLp hΩ cv)
      mG (cont_memLp hΩ cv) hG' (self_tendsto _)
    have e : ∀ n, ∫ z in Ω, (f n).1 z * fderiv ℝ φ z v = -∫ z in Ω, inner ℝ (gradient (f n).1 z) (φ z • v) :=
      fun n => by
        rw [c1_weak (cd (f n)) φ hφ hc hs v]
        simp only [inner_gradient_left, map_smul, smul_eq_mul, mul_comm]
    have := tendsto_nhds_unique (t1.congr e) t2.neg
    rw [this]
    simp only [hg, real_inner_smul_right, InnerProductSpace.toDual_apply_apply, mul_comm]
  have mH : MemH1 Ω u := ⟨mu, g, mg, hw⟩
  refine ⟨u, mH, hu', hG'.congr fun n => ?_⟩
  refine eLpNorm_congr_norm_ae ((grad_cont (cd (f n))).aestronglyMeasurable.sub mG.aestronglyMeasurable)
    (((cd (f n)).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
      (weakDeriv_spec mH).1.aestronglyMeasurable) ?_
  filter_upwards [weakDeriv_ae_eq hΩ.isOpen mu mg hw] with z hz
  rw [Pi.sub_apply, Pi.sub_apply, hz, hg, gradient, ← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ ℂ),
    map_sub, LinearIsometryEquiv.apply_symm_apply]

/-- Adding a constant to an `H¹` function. -/
lemma add_const_H1 {u : ℂ → ℝ} {f : ℕ → C1} (hu : MemH1 Ω u) (h : TendstoH1 Ω (fun n => (f n).1) u) (k : ℝ) :
    MemH1 Ω (fun z => u z + k) ∧ TendstoH1 Ω (fun n z => (f n).1 z + k) (fun z => u z + k) := by
  have := dom_fin hΩ
  have ck : ContDiff ℝ 1 fun _ : ℂ => k := contDiff_const
  obtain ⟨w1, w2⟩ := weakDeriv_spec hu
  have mk : MemLp (fun z => u z + k) 2 (volume.restrict Ω) := hu.1.add (memLp_const k)
  have hw : IsWeakDeriv Ω (fun z => u z + k) (weakDeriv Ω u) := fun φ hφ hc hs v => by
    have cd' : Continuous fun z => fderiv ℝ φ z v :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have a := w2 φ hφ hc hs v
    have b := c1_weak (Ω := Ω) ck φ hφ hc hs v
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, integral_zero,
      neg_zero] at b
    simp only [add_mul]
    have i1 : Integrable (fun z => u z * fderiv ℝ φ z v) (volume.restrict Ω) :=
      hu.1.integrable_mul (cont_memLp hΩ cd')
    have i2 : Integrable (fun z => k * fderiv ℝ φ z v) (volume.restrict Ω) :=
      (memLp_const (p := 2) k).integrable_mul (cont_memLp hΩ cd')
    rw [integral_add i1 i2, a, b, add_zero]
  refine ⟨⟨mk, _, w1, hw⟩, ?_, ?_⟩
  · refine h.1.congr fun n => ?_
    congr 1; ext z; simp
  · refine h.2.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [weakDeriv_ae_eq hΩ.isOpen mk w1 hw] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, hz, fderiv_add_const]

omit hΩ in
lemma dirH_symm (u v : ℂ → ℝ) : dirH Ω u v = dirH Ω v u := by simp only [dirH, real_inner_comm]
omit hΩ in
lemma mass_symm (u v : ℂ → ℝ) : mass Ω u v = mass Ω v u := by simp only [mass, mul_comm]
omit hΩ in
/-- Solutions for the same `c` have the same boundary integral. -/
lemma sol_unique {c : ℝ} {u v : ℂ → ℝ} (hu : IsSolH Ω c u) (hv : IsSolH Ω c v) : bdryH Ω u = bdryH Ω v := by
  have a := hu.2 v hv.1
  have b := hv.2 u hu.1
  rw [dirH_symm, mass_symm] at b
  linarith
end

section
variable {Ω : Set ℂ} (hΩ : Dom Ω) {σ : ℂ ≃ₗᵢ[ℝ] ℂ} (H : Symm Ω σ)
include hΩ in
/-- Limits along a smooth sequence, in terms of the abstract system. -/
lemma lims {u : ℂ → ℝ} {f : ℕ → C1} (hu : MemH1 Ω u) (h : TendstoH1 Ω (fun n => (f n).1) u) :
    Tendsto (fun n => (sys H).D (f n) (f n)) atTop (𝓝 (dirH Ω u u)) ∧
    Tendsto (fun n => (sys H).M (f n) (f n)) atTop (𝓝 (mass Ω u u)) ∧
    Tendsto (fun n => (sys H).M (f n) (sys H).e) atTop (𝓝 (∫ z in Ω, u z)) ∧
    Tendsto (fun n => (sys H).l (f n)) atTop (𝓝 (bdryH Ω u)) := by
  have hf := fun n => cd (f n)
  refine ⟨dir_tendsto hΩ hu hu hf hf h h, mass_tendsto hΩ hu hu hf hf h h, ?_,
    bdry_tendsto hΩ H.perim hu hf h⟩
  simp_rw [sysMe]
  exact mean_tendsto hΩ hu hf h

include hΩ H in
/-- The infimum over `H¹` is the infimum over `C¹`. -/
theorem muH_gen {q : ℂ → ℝ} (qc : ContDiff ℝ 1 q) (q0 : ∫ z in Ω, q z = 0) (qp : 0 < mass Ω q q) :
    muTwoH Ω = muTwo Ω := by
  refine le_antisymm (csInf_le_csInf ⟨0, ?_⟩ ⟨_, q, qc, q0, qp, rfl⟩ ?_)
    (le_csInf ⟨_, q, c1_memH1 hΩ qc, q0, qp, rfl⟩ ?_)
  · rintro _ ⟨u, -, -, hp, rfl⟩
    exact div_nonneg (integral_nonneg fun z => real_inner_self_nonneg) hp.le
  · rintro _ ⟨u, hu, h0, hp, rfl⟩
    exact ⟨u, c1_memH1 hΩ hu, h0, hp, by rw [dirH_c1 hΩ hu hu]⟩
  · rintro _ ⟨u, hu, h0, hp, rfl⟩
    obtain ⟨f, hf⟩ := exists_c1 hΩ hu
    obtain ⟨t1, t2, t3, -⟩ := lims hΩ H hu hf
    rw [h0] at t3
    rw [le_div_iff₀ hp, ← sys_mu H]
    have key : ∀ n, (sys H).mu * ((sys H).M (f n) (f n) - (sys H).M (f n) (sys H).e ^ 2 / (sys H).M (sys H).e (sys H).e) ≤ (sys H).D (f n) (f n) :=
      fun n => by
        have hA := (sys H).A
        have h := (sys H).mu_low (u := f n - ((sys H).M (f n) (sys H).e / (sys H).M (sys H).e (sys H).e) • (sys H).e) (by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          field_simp; ring)
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, (sys H).De,
          (sys H).Dc (f n) (sys H).e, (sys H).Mc (sys H).e (f n)] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
        field_simp; ring
    have := le_of_tendsto_of_tendsto' ((t2.sub ((t3.pow 2).div_const _)).const_mul (sys H).mu) t1 key
    simpa using this

include hΩ H in
theorem kaH_gen {q : ℂ → ℝ} (qc : ContDiff ℝ 1 q) (q0 : ∫ z in Ω, q z = 0) (qp : 0 < mass Ω q q) :
    kappaH Ω = kappaOne Ω := by
  let w : ℂ → ℝ := fun z => q z - bdry Ω q / perimeter Ω
  have wc : ContDiff ℝ 1 w := qc.sub contDiff_const
  have hP := H.perim
  let z : C1 := ⟨q, qc⟩
  have hw : (z - ((sys H).l z / (sys H).l (sys H).e) • (sys H).e).1 = w := by
    ext x
    change q x - bdry Ω q / (sys H).l (sys H).e * 1 = _
    rw [sysP, mul_one]
  have w0 : bdry Ω w = 0 := by
    have hl := (sys H).P
    rw [← hw]
    change (sys H).l (z - ((sys H).l z / (sys H).l (sys H).e) • (sys H).e) = 0
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp; ring
  have wp : 0 < mass Ω w w := by
    have hA := (sys H).A
    have h1 : (sys H).M z (sys H).e = 0 := by rw [sysMe]; exact q0
    have h2 : 0 < (sys H).M z z := qp
    rw [← hw]
    change 0 < (sys H).M (z - ((sys H).l z / (sys H).l (sys H).e) • (sys H).e) (z - ((sys H).l z / (sys H).l (sys H).e) • (sys H).e)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, (sys H).Mc (sys H).e z, h1]
    nlinarith [mul_nonneg (mul_self_nonneg ((sys H).l z / (sys H).l (sys H).e)) hA.le]
  refine le_antisymm (csInf_le_csInf ⟨0, ?_⟩ ⟨_, w, wc, w0, wp, rfl⟩ ?_)
    (le_csInf ⟨_, w, c1_memH1 hΩ wc, by rw [bdryH_c1 hΩ wc, w0], wp, rfl⟩ ?_)
  · rintro _ ⟨u, -, -, hp, rfl⟩
    exact div_nonneg (integral_nonneg fun z => real_inner_self_nonneg) hp.le
  · rintro _ ⟨u, hu, h0, hp, rfl⟩
    exact ⟨u, c1_memH1 hΩ hu, by rw [bdryH_c1 hΩ hu, h0], hp, by rw [dirH_c1 hΩ hu hu]⟩
  · rintro _ ⟨u, hu, h0, hp, rfl⟩
    obtain ⟨f, hf⟩ := exists_c1 hΩ hu
    obtain ⟨t1, t2, t3, t4⟩ := lims hΩ H hu hf
    rw [h0] at t4
    rw [le_div_iff₀ hp, ← sys_ka H]
    have key : ∀ n, (sys H).ka * ((sys H).M (f n) (f n) - 2 * ((sys H).l (f n) / (sys H).l (sys H).e) * (sys H).M (f n) (sys H).e
        + ((sys H).l (f n) / (sys H).l (sys H).e) ^ 2 * (sys H).M (sys H).e (sys H).e) ≤ (sys H).D (f n) (f n) :=
      fun n => by
        have hl := (sys H).P
        have h := (sys H).ka_low (u := f n - ((sys H).l (f n) / (sys H).l (sys H).e) • (sys H).e) (by
          simp only [map_sub, map_smul, smul_eq_mul]
          field_simp; ring)
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, (sys H).De,
          (sys H).Dc (f n) (sys H).e, (sys H).Mc (sys H).e (f n)] at h
        exact le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))
    have t5 := t4.div_const ((sys H).l (sys H).e)
    have := le_of_tendsto_of_tendsto' (((t2.sub ((t5.const_mul 2).mul t3)).add
      ((t5.pow 2).mul_const _)).const_mul (sys H).ka) t1 key
    simpa using this

include hΩ in
lemma toLp_M (f g : C1) : ‖(cont_memLp hΩ (cd f).continuous).toLp f.1 - (cont_memLp hΩ (cd g).continuous).toLp g.1‖^2
    = (sys H).M (f - g) (f - g) := by
  rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  change _ = ∫ x in Ω, _
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp ((cont_memLp hΩ (cd f).continuous).sub
    (cont_memLp hΩ (cd g).continuous))] with x hx
  rw [hx]; simp; ring
include hΩ in
lemma toLp_D (f g : C1) : ‖(cont_memLp hΩ (grad_cont (cd f))).toLp (gradient f.1) -
    (cont_memLp hΩ (grad_cont (cd g))).toLp (gradient g.1)‖^2 = (sys H).D (f - g) (f - g) := by
  rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  change _ = ∫ x in Ω, _
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp ((cont_memLp hΩ (grad_cont (cd f))).sub
    (cont_memLp hΩ (grad_cont (cd g))))] with x hx
  have e : gradient (f - g).1 x = gradient f.1 x - gradient g.1 x := by
    have := grad_add (cd (f - g)) (cd g) x
    rw [← Submodule.coe_add, sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  rw [hx, e]; rfl

end
end Neumann
