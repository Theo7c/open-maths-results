import NEUMANN.System
import NEUMANN.Poinc
import NEUMANN.Green
/-! The `2 × 1` rectangle, and the failure of the literal Conjecture 2. -/
open MeasureTheory Set
open scoped Real
namespace Neumann

lemma flipX_mk (x y : ℝ) : flipX ⟨x, y⟩ = ⟨-x, y⟩ := by
  apply Complex.ext <;> simp [flipX]
lemma conj_mk (x y : ℝ) : Complex.conjLIE ⟨x, y⟩ = ⟨x, -y⟩ := by
  apply Complex.ext <;> simp

lemma mem_R (x y : ℝ) : (⟨x, y⟩ : ℂ) ∈ R ↔ (-1 < x ∧ x < 1) ∧ (-(1/2) < y ∧ y < 1/2) := by
  simp only [R, Complex.mem_reProdIm, mem_Ioo]

lemma perim_R : perimeter R = 6 := by
  have h := bdry_R (f := fun _ => 1) continuous_const
  simp only [bdry, setIntegral_const, Measure.real, smul_eq_mul, mul_one, intervalIntegral.integral_const] at h
  rw [perimeter, h]; norm_num

lemma area_R : area R = 2 := by
  have h := R_xy (f := fun _ => 1) continuous_const
  simp only [setIntegral_const, Measure.real, smul_eq_mul, mul_one, intervalIntegral.integral_const] at h
  rw [area, h]; norm_num

lemma zero_mem_R : (0:ℂ) ∈ R := (mem_R 0 0).2 (by norm_num)

lemma symm_flip : Symm R flipX where
  isOpen := R_open
  bdd := R_bdd
  nonempty := ⟨0, zero_mem_R⟩
  perim := by rw [perim_R]; norm_num
  invol := by rintro ⟨x, y⟩; rw [flipX_mk, flipX_mk, neg_neg]
  inv := by
    rintro ⟨x, y⟩; rw [flipX_mk, mem_R, mem_R]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

lemma symm_conj : Symm R Complex.conjLIE where
  isOpen := R_open
  bdd := R_bdd
  nonempty := ⟨0, zero_mem_R⟩
  perim := by rw [perim_R]; norm_num
  invol := by rintro ⟨x, y⟩; rw [conj_mk, conj_mk, neg_neg]
  inv := by
    rintro ⟨x, y⟩; rw [conj_mk, mem_R, mem_R]
    constructor <;> rintro ⟨h3, ⟨h1, h2⟩⟩ <;> exact ⟨h3, ⟨by linarith, by linarith⟩⟩

lemma mass_zero {u : ℂ → ℝ} (hu : Continuous u) (h : mass R u u = 0) : ∀ z ∈ R, u z = 0 := by
  have hi : IntegrableOn (fun z => u z * u z) R := intOn R_bdd (hu.mul hu)
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun z => mul_self_nonneg (u z)) hi).1 h
  have h2 := Measure.eqOn_open_of_ae_eq h1 R_open (hu.mul hu).continuousOn continuousOn_const
  intro z hz
  exact mul_self_eq_zero.1 (h2 hz)

lemma mass_pos {u : ℂ → ℝ} (hu : Continuous u) {z : ℂ} (hz : z ∈ R) (h : u z ≠ 0) : 0 < mass R u u :=
  (integral_nonneg fun z => mul_self_nonneg (u z)).lt_of_ne fun h0 => h (mass_zero hu h0.symm z hz)

/-- A weak eigenfunction with nonzero eigenvalue has mean zero. -/
lemma mean_zero {u : ℂ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ p : ℂ → ℝ, ContDiff ℝ 1 p → dir R u p = c * mass R u p) : ∫ z in R, u z = 0 := by
  have := h (fun _ => 1) contDiff_const
  simp only [dir, grad_const, inner_zero_right, integral_zero, mass, mul_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hc

lemma sin_cd : ContDiff ℝ 1 fun z : ℂ => Real.sin (π/2 * z.re) := by
  have h1 : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  fun_prop
lemma cos_cd : ContDiff ℝ 1 fun z : ℂ => Real.cos (π * z.re) := by
  have h1 : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  fun_prop

lemma sin_pos : 0 < mass R (fun z => Real.sin (π/2 * z.re)) (fun z => Real.sin (π/2 * z.re)) := by
  refine mass_pos sin_cd.continuous ((mem_R (1/2) 0).2 (by norm_num)) ?_
  simp only [q1]; positivity
lemma cos_pos' : 0 < mass R (fun z => Real.cos (π * z.re)) (fun z => Real.cos (π * z.re)) :=
  mass_pos cos_cd.continuous zero_mem_R (by simp)

lemma pi_ne : π^2/4 ≠ 0 := by positivity

lemma mu_R : muTwo R = π^2/4 := by
  have hm := mean_zero pi_ne fun p hp => sin_weak hp
  have hq : π^2/4 = dir R (fun z => Real.sin (π/2 * z.re)) (fun z => Real.sin (π/2 * z.re)) /
      mass R (fun z => Real.sin (π/2 * z.re)) (fun z => Real.sin (π/2 * z.re)) := by
    rw [eq_div_iff sin_pos.ne', sin_weak sin_cd]
  have lb : ∀ q ∈ {q | ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ ∫ z in R, u z = 0 ∧ 0 < mass R u u ∧
    q = dir R u u / mass R u u}, π^2/4 ≤ q := by
    rintro q ⟨u, hu, h0, hp, rfl⟩
    exact (le_div_iff₀ hp).2 (poinc hu h0)
  exact le_antisymm (csInf_le ⟨_, lb⟩ ⟨_, sin_cd, hm, sin_pos, hq⟩)
    (le_csInf ⟨_, _, sin_cd, hm, sin_pos, hq⟩ lb)

lemma muEven_R : π^2 ≤ muEven R flipX := by
  refine le_csInf ⟨_, _, cos_cd, ?_, mean_zero (by positivity) fun p hp => cos_weak hp, cos_pos', rfl⟩ ?_
  · rintro ⟨x, y⟩; rw [flipX_mk]; simp
  · rintro q ⟨u, hu, hs, h0, hp, rfl⟩
    refine (le_div_iff₀ hp).2 (poinc_even hu h0 fun x y => ?_)
    rw [← flipX_mk, hs]

lemma gap : π^2/4 < muEven R flipX := lt_of_lt_of_le (by linarith [show 0 < π^2 by positivity]) muEven_R

lemma F_R : F R flipX (muTwo R) = ((8 + 2*π : ℝ) : EReal) := by
  rw [mu_R, ← lemma1 R flipX symm_flip (π^2/4) u0 (by positivity) gap u0_sol, u0_bdry]

lemma ka_R : kappaOne R = π^2/4 := by
  rw [← mu_R]
  refine (lemma2 R flipX symm_flip (by rw [mu_R]; exact gap)).2 ?_
  rw [F_R]; exact EReal.coe_nonneg.2 (by positivity)

lemma modes_even (u : ℂ → ℝ) (h : IsMode R (muTwo R) u) : ∀ z ∈ R, u (starRingEnd ℂ z) = u z := by
  obtain ⟨hu, -, hw⟩ := h
  rw [mu_R] at hw
  let S := sys symm_conj
  obtain ⟨o, v, huv, ho, hv⟩ := S.split ⟨u, hu⟩
  obtain ⟨c1, c2, -⟩ := S.cross ho hv
  have h1 : S.D ⟨u, hu⟩ o = π^2/4 * S.M ⟨u, hu⟩ o := hw o.1 (cd o)
  rw [huv] at h1
  simp only [map_add, LinearMap.add_apply, S.Dc v o, S.Mc v o, c1, c2, add_zero] at h1
  have hodd : ∀ z, o.1 (Complex.conjLIE z) = -o.1 z := fun z => congrFun (congrArg Subtype.val ho) z
  have h2 : π^2 * S.M o o ≤ S.D o o := poinc_odd (cd o) fun x y => by rw [← conj_mk, hodd]
  have h3 : S.M o o = 0 := by
    have := S.M0 o
    have hp : 0 < π^2 := by positivity
    rw [h1] at h2
    nlinarith
  have h4 := mass_zero (cd o).continuous h3
  have hv' := (sys_even symm_conj v).1 hv
  intro z hz
  have e : ∀ w, u w = o.1 w + v.1 w := fun w => congrFun (congrArg Subtype.val huv) w
  have e1 := hodd z
  have e2 := hv' z
  have e3 : starRingEnd ℂ z = Complex.conjLIE z := rfl
  rw [e3, e, e, e1, e2, h4 z hz, neg_zero]

theorem sin_mode : IsMode R (muTwo R) (fun z => Real.sin (π/2 * z.re)) := by
  rw [mu_R]; exact ⟨sin_cd, sin_pos, fun p hp => sin_weak hp⟩

theorem rectangle : Rectangle := ⟨mu_R, ka_R, F_R, sin_mode, modes_even⟩

lemma R_convex : Convex ℝ R :=
  ((convex_Ioo (-1:ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-(1/2):ℝ) (1/2)).linear_preimage Complex.imLm)

theorem not_conjecture2 : ¬ Conjecture2 := fun h => by
  have := h R R_open R_convex R_bdd ⟨0, zero_mem_R⟩
    (fun z => symm_conj.inv z) ⟨_, sin_mode⟩ modes_even
  rw [ka_R, mu_R] at this
  exact lt_irrefl _ this

end Neumann
#print axioms Neumann.lemma1
#print axioms Neumann.lemma2
#print axioms Neumann.lemma3
#print axioms Neumann.rectangle
#print axioms Neumann.not_conjecture2
