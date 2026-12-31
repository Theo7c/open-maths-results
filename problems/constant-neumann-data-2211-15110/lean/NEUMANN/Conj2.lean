import NEUMANN.Main
import NEUMANN.H1
/-! The literal Conjecture 2 of the source over `H¹`: false for the `2 × 1` rectangle. -/
open MeasureTheory Set Filter RobinDisc
open scoped Real ENNReal Topology
namespace Neumann

/-- `u ∈ H¹(Ω)` is a Neumann eigenfunction for `c`, weakly. -/
def IsModeH (Ω : Set ℂ) (c : ℝ) (u : ℂ → ℝ) : Prop :=
  MemH1 Ω u ∧ 0 < mass Ω u u ∧ ∀ p : ℂ → ℝ, MemH1 Ω p → dirH Ω u p = c * mass Ω u p

/-- Conjecture 2 of the source read literally, for convex domains with mirror line `y = 0`: if `μ₂` has
an eigenfunction and all of them are even in `y`, then `κ₁ < μ₂`. -/
def Conjecture2H : Prop := ∀ Ω : Set ℂ, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
  (∀ z, starRingEnd ℂ z ∈ Ω ↔ z ∈ Ω) → (∃ u, IsModeH Ω (muTwoH Ω) u) →
  (∀ u, IsModeH Ω (muTwoH Ω) u → ∀ᵐ z ∂volume.restrict Ω, u (starRingEnd ℂ z) = u z) →
  kappaH Ω < muTwoH Ω

lemma dom_R : Dom R := ⟨R_open, R_convex, R_bdd, 0, zero_mem_R⟩
lemma sin_mean : ∫ z in R, Real.sin (π/2 * z.re) = 0 := mean_zero pi_ne fun _ hp => sin_weak hp
lemma muH_R : muTwoH R = π^2/4 := (muH_gen dom_R symm_conj sin_cd sin_mean sin_pos).trans mu_R
lemma kaH_R : kappaH R = π^2/4 := (kaH_gen dom_R symm_conj sin_cd sin_mean sin_pos).trans ka_R

lemma sin_modeH : IsModeH R (muTwoH R) (fun z => Real.sin (π/2 * z.re)) := by
  rw [muH_R]
  have hs := c1_memH1 dom_R sin_cd
  refine ⟨hs, sin_pos, fun p hp => ?_⟩
  obtain ⟨f, hf⟩ := exists_c1 dom_R hp
  have t1 := dirH_tendsto dom_R hs hp (fun n => cd (f n)) hf
  have t2 := massH_tendsto dom_R hs hp (fun n => cd (f n)) hf
  refine tendsto_nhds_unique t1 ((t2.const_mul _).congr fun n => ?_)
  rw [dirH_c1 dom_R sin_cd (cd (f n)), sin_weak (cd (f n))]

/-- Every `H¹` eigenfunction of the rectangle for `μ₂` is even in `y`. -/
lemma modes_evenH (u : ℂ → ℝ) (h : IsModeH R (muTwoH R) u) :
    ∀ᵐ z ∂volume.restrict R, u (starRingEnd ℂ z) = u z := by
  obtain ⟨hu, -, hw⟩ := h
  rw [muH_R] at hw
  let T := sys symm_conj
  obtain ⟨f, hf⟩ := exists_c1 dom_R hu
  let o : ℕ → C1 := fun n => (1/2:ℝ) • (f n - T.s (f n))
  let v : ℕ → C1 := fun n => (1/2:ℝ) • (f n + T.s (f n))
  have hov : ∀ n, f n = o n + v n := fun n => by simp only [o, v]; module
  have ho : ∀ n, T.s (o n) = -o n := fun n => by simp only [o, map_smul, map_sub, T.ss]; module
  have hv : ∀ n, T.s (v n) = v n := fun n => by simp only [v, map_smul, map_add, T.ss]; module
  -- the odd parts converge in `H¹`
  have le : ∀ n m, T.M (o n - o m) (o n - o m) ≤ T.M (f n - f m) (f n - f m) ∧
      T.D (o n - o m) (o n - o m) ≤ T.D (f n - f m) (f n - f m) := fun n m => by
    have e : f n - f m = (o n - o m) + (v n - v m) := by rw [hov n, hov m]; abel
    obtain ⟨c1, c2, -⟩ := T.cross (o := o n - o m) (v := v n - v m) (by rw [map_sub, ho, ho]; abel)
      (by rw [map_sub, hv, hv])
    have p1 := T.M0 (v n - v m)
    have p2 := T.D0 (v n - v m)
    rw [e]
    simp only [map_add (T.M), map_add (T.D), map_add, LinearMap.add_apply, T.Dc (v n - v m) (o n - o m),
      T.Mc (v n - v m) (o n - o m), c1, c2]
    constructor <;> linarith
  have cau : ∀ {E : Type} [NormedAddCommGroup E] (F G : ℕ → E), (∀ n m, ‖F n - F m‖^2 ≤ ‖G n - G m‖^2) →
      CauchySeq G → CauchySeq F := fun F G h hG => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hG ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_sq_le_sq (h m n) (norm_nonneg _)
  have c1 := cau (fun n => (cont_memLp dom_R (cd (o n)).continuous).toLp (o n).1)
    (fun n => (cont_memLp dom_R (cd (f n)).continuous).toLp (f n).1)
    (fun n m => by rw [toLp_M dom_R symm_conj, toLp_M dom_R symm_conj]; exact (le n m).1)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ hu.1).2 hf.1).cauchySeq
  have c2 := cau (fun n => (cont_memLp dom_R (grad_cont (cd (o n)))).toLp (gradient (o n).1))
    (fun n => (cont_memLp dom_R (grad_cont (cd (f n)))).toLp (gradient (f n).1))
    (fun n m => by rw [toLp_D dom_R symm_conj, toLp_D dom_R symm_conj]; exact (le n m).2)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ (gradH_memLp hu)).2
      (grad_conv hu (fun n => cd (f n)) hf)).cauchySeq
  obtain ⟨w, hwm, tw⟩ := limit_H1 dom_R c1 c2
  -- the limit of the odd parts vanishes
  have co := fun n => cd (o n)
  have cf := fun n => cd (f n)
  have a1 := dir_tendsto dom_R hu hwm cf co hf tw
  have a2 := mass_tendsto dom_R hu hwm cf co hf tw
  have b1 := dir_tendsto dom_R hwm hwm co co tw tw
  have b2 := mass_tendsto dom_R hwm hwm co co tw tw
  have cr : ∀ n, T.D (f n) (o n) = T.D (o n) (o n) ∧ T.M (f n) (o n) = T.M (o n) (o n) := fun n => by
    obtain ⟨c1, c2, -⟩ := T.cross (ho n) (hv n)
    have e : T.D (f n) = T.D (o n) + T.D (v n) := by rw [← map_add, ← hov n]
    have e' : T.M (f n) = T.M (o n) + T.M (v n) := by rw [← map_add, ← hov n]
    rw [e, e', LinearMap.add_apply, LinearMap.add_apply, T.Dc (v n), T.Mc (v n), c1, c2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have d1 : dirH R u w = dirH R w w := tendsto_nhds_unique a1 (b1.congr fun n => ((cr n).1).symm)
  have d2 : mass R u w = mass R w w := tendsto_nhds_unique a2 (b2.congr fun n => ((cr n).2).symm)
  have d3 := hw w hwm
  rw [d1, d2] at d3
  have d4 : π^2 * mass R w w ≤ dirH R w w := by
    refine le_of_tendsto_of_tendsto' (b2.const_mul _) b1 fun n => poinc_odd (cd (o n)) fun x y => ?_
    rw [← conj_mk]; exact congrFun (congrArg Subtype.val (ho n)) _
  have d5 : mass R w w = 0 := by
    have h0 : 0 ≤ mass R w w := integral_nonneg fun z => mul_self_nonneg _
    have hp : 0 < π^2 := by positivity
    nlinarith
  have wz : w =ᵐ[volume.restrict R] 0 := by
    have hi : Integrable (fun z => w z * w z) (volume.restrict R) := hwm.1.integrable_mul hwm.1
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg (w z)) hi).1 d5] with z hz
    exact mul_self_eq_zero.1 hz
  -- so `u` is even
  have mp : MeasurePreserving Complex.conjLIE (volume.restrict R) (volume.restrict R) := by
    have h := (Complex.conjLIE.measurePreserving).restrict_preimage R_open.measurableSet
    have e : Complex.conjLIE ⁻¹' R = R := by ext z; exact symm_conj.inv z
    rwa [e] at h
  have mu' := hu.1.comp_measurePreserving mp
  have k1 : Tendsto (fun n => eLpNorm ((f n).1 ∘ Complex.conjLIE - u ∘ Complex.conjLIE) 2 (volume.restrict R))
      atTop (𝓝 0) := hf.1.congr fun n =>
    (eLpNorm_comp_measurePreserving ((cd (f n)).continuous.aestronglyMeasurable.sub
      hu.1.aestronglyMeasurable) mp).symm
  have L1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (f n).1)
    (fun n => cont_memLp dom_R (cd (f n)).continuous) u hu.1).2 hf.1
  have L2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (f n).1 ∘ Complex.conjLIE)
    (fun n => (cont_memLp dom_R (cd (f n)).continuous).comp_measurePreserving mp) _ mu').2 k1
  have L3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (o n).1)
    (fun n => cont_memLp dom_R (cd (o n)).continuous) w hwm.1).2 tw.1
  have L4 := tendsto_nhds_unique (((L1.sub L2).const_smul (1/2:ℝ)).congr fun n => by
    rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul]; rfl) L3
  have L5 : (1/2:ℝ) • (hu.1.toLp u - mu'.toLp _) = 0 := by
    rw [L4]; exact (MemLp.toLp_eq_toLp_iff hwm.1 MemLp.zero).2 wz
  have L6 := sub_eq_zero.1 ((smul_eq_zero.1 L5).resolve_left (by norm_num))
  filter_upwards [(MemLp.toLp_eq_toLp_iff hu.1 mu').1 L6] with z hz
  exact hz.symm

/-- **The literal Conjecture 2 is false**: the rectangle has `κ₁ = μ₂ = π²/4` and only even modes. -/
theorem not_conjecture2H : ¬ Conjecture2H := fun h => by
  have := h R R_open R_convex R_bdd ⟨0, zero_mem_R⟩ (fun z => symm_conj.inv z) ⟨_, sin_modeH⟩ modes_evenH
  rw [kaH_R, muH_R] at this
  exact lt_irrefl _ this

end Neumann
#print axioms Neumann.not_conjecture2H
