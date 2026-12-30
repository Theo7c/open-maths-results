import WidomJulia.Extend

/-! The exterior coordinate `φ` of a polynomial with connected Julia set, on the open sets
`{|Pᴺ z| > R}`. Logarithms of `(z - a) / (z - b)`, `a, b` in the Julia set, exist there because
the Julia set is connected. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

/-- A logarithm of `(z - a) / (z - b)` away from a preconnected set that contains `a` and `b`. -/
lemma exists_log_ratio {J : Set ℂ} (hJ : IsPreconnected J) {ε : ℝ} (hε : 0 < ε) {a b : ℂ}
    (ha : a ∈ J) (hb : b ∈ J) : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l {z | ε < infDist z J} ∧
      (∀ z, ε < infDist z J → Complex.exp (l z) = (z - a) / (z - b)) ∧
      Tendsto l (cobounded ℂ) (𝓝 0) := by
  let Q : ℂ → Prop := fun a => ∃ l : ℂ → ℂ, DifferentiableOn ℂ l {z | ε < infDist z J} ∧
      (∀ z, ε < infDist z J → Complex.exp (l z) = (z - a) / (z - b)) ∧
      Tendsto l (cobounded ℂ) (𝓝 0)
  have hfar : ∀ z, ε < infDist z J → ∀ y ∈ J, ε < ‖z - y‖ := fun z hz y hy => by
    rw [← dist_eq_norm]; exact hz.trans_le (infDist_le_dist_of_mem hy)
  have hQb : Q b := ⟨fun _ => 0, differentiableOn_const _, fun z hz => by
    have h1 : z - b ≠ 0 := norm_pos_iff.1 (hε.trans (hfar z hz b hb))
    rw [Complex.exp_zero, div_self h1], tendsto_const_nhds⟩
  have hstep : ∀ x ∈ J, ∀ y ∈ J, dist x y < ε → Q x → Q y := by
    rintro x hx y hy hxy ⟨l, hl, hle, hlt⟩
    have hsl : ∀ z, ε < infDist z J → 1 + (x - y) / (z - x) ∈ Complex.slitPlane := fun z hz => by
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div, div_lt_one (hε.trans (hfar z hz x hx)), ← dist_eq_norm]
      exact hxy.trans (hfar z hz x hx)
    refine ⟨fun z => l z + Complex.log (1 + (x - y) / (z - x)), ?_, fun z hz => ?_, ?_⟩
    · refine hl.add fun z hz => ?_
      have h1 : z - x ≠ 0 := norm_pos_iff.1 (hε.trans (hfar z hz x hx))
      have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 + (x - y) / (z - x)) z :=
        ((differentiableAt_const (x - y)).div (differentiableAt_id.sub_const x) h1).const_add 1
      exact (h2.clog (hsl z hz)).differentiableWithinAt
    · have h1 : z - x ≠ 0 := norm_pos_iff.1 (hε.trans (hfar z hz x hx))
      have h2 : z - b ≠ 0 := norm_pos_iff.1 (hε.trans (hfar z hz b hb))
      rw [Complex.exp_add, hle z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz))]
      field_simp; ring
    · have h1 : Tendsto (fun z : ℂ => 1 + (x - y) / (z - x)) (cobounded ℂ) (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have h2 : Tendsto (fun z : ℂ => z - x) (cobounded ℂ) (cobounded ℂ) :=
          tendsto_sub_const_cobounded x
        have h3 := (tendsto_inv₀_cobounded.comp h2).const_mul (x - y)
        simpa [div_eq_mul_inv, Function.comp_def] using h3
      have h4 : ContinuousAt Complex.log (1 + 0) := by
        rw [add_zero]; exact continuousAt_clog Complex.one_mem_slitPlane
      have h5 := h4.tendsto.comp h1
      rw [add_zero, Complex.log_one] at h5
      simpa using hlt.add h5
  by_contra hQa
  have hQa' : ¬ Q a := hQa
  obtain ⟨x, hxJ, hx1, hx2⟩ := hJ (⋃ y ∈ {y | y ∈ J ∧ Q y}, ball y ε)
    (⋃ y ∈ {y | y ∈ J ∧ ¬ Q y}, ball y ε)
    (isOpen_biUnion fun _ _ => isOpen_ball) (isOpen_biUnion fun _ _ => isOpen_ball)
    (fun y hy => by
      by_cases h : Q y
      · exact Or.inl (mem_biUnion (show y ∈ {y | y ∈ J ∧ Q y} from ⟨hy, h⟩) (mem_ball_self hε))
      · exact Or.inr (mem_biUnion (show y ∈ {y | y ∈ J ∧ ¬ Q y} from ⟨hy, h⟩) (mem_ball_self hε)))
    ⟨b, hb, mem_biUnion (show b ∈ {y | y ∈ J ∧ Q y} from ⟨hb, hQb⟩) (mem_ball_self hε)⟩
    ⟨a, ha, mem_biUnion (show a ∈ {y | y ∈ J ∧ ¬ Q y} from ⟨ha, hQa'⟩) (mem_ball_self hε)⟩
  obtain ⟨y1, ⟨hy1, hQ1⟩, hd1⟩ := mem_iUnion₂.1 hx1
  obtain ⟨y2, ⟨hy2, hQ2⟩, hd2⟩ := mem_iUnion₂.1 hx2
  have hQx := hstep y1 hy1 x hxJ (by rw [dist_comm]; exact hd1) hQ1
  exact hQ2 (hstep x hxJ y2 hy2 hd2 hQx)

/-- The same for a product over a multiset. -/
lemma exists_log_prod {J : Set ℂ} (hJ : IsPreconnected J) {ε : ℝ} (hε : 0 < ε) {b : ℂ}
    (hb : b ∈ J) (s : Multiset ℂ) : (∀ a ∈ s, a ∈ J) →
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l {z | ε < infDist z J} ∧
      (∀ z, ε < infDist z J →
        Complex.exp (l z) = (s.map fun a => z - a).prod / (z - b) ^ Multiset.card s) ∧
      Tendsto l (cobounded ℂ) (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, differentiableOn_const _, by simp, tendsto_const_nhds⟩
  | cons a s ih =>
    intro hs
    obtain ⟨l, hl, hle, hlt⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    obtain ⟨m, hm, hme, hmt⟩ := exists_log_ratio hJ hε (hs a (Multiset.mem_cons_self a s)) hb
    refine ⟨fun z => m z + l z, hm.add hl, fun z hz => ?_, by simpa using hmt.add hlt⟩
    rw [Complex.exp_add, hme z hz, hle z hz, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, pow_succ', div_mul_div_comm]

/-- A radius beyond which the polynomial grows like its leading term. -/
structure Growth (P : ℂ[X]) (R : ℝ) : Prop where
  four : 4 ≤ R
  low : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ^ P.natDegree / 2 ≤ ‖P.eval z‖

/-- The tail of a monic centred polynomial. -/
lemma poly_tail {P : ℂ[X]} (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖P.eval z - z ^ P.natDegree‖ ≤ C * ‖z‖ ^ (P.natDegree - 2) := by
  refine ⟨∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z hz => ?_⟩
  have e : P.eval z - z ^ P.natDegree = ∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, add_sub_cancel_right]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  by_cases h : i = P.natDegree - 1
  · rw [h, hc, norm_zero, zero_mul, zero_mul]
  · have := Finset.mem_range.1 hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by omega)) (norm_nonneg _)

lemma exists_growth {P : ℂ[X]} (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) : ∃ R, Growth P R := by
  obtain ⟨C, hC0, hC⟩ := poly_tail hP hd hc
  refine ⟨max 4 (2 * C), le_max_left _ _, fun z hz => ?_⟩
  have h4 : 4 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hC2 : 2 * C ≤ ‖z‖ := (le_max_right _ _).trans hz
  have h1 := hC z (by linarith)
  have h2 := norm_sub_norm_le (z ^ P.natDegree) (P.eval z)
  rw [norm_sub_rev, norm_pow] at h2
  have e : ‖z‖ ^ P.natDegree = ‖z‖ ^ (P.natDegree - 2) * ‖z‖ ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h3 : 0 < ‖z‖ ^ (P.natDegree - 2) := by positivity
  have h5 : C * ‖z‖ ^ (P.natDegree - 2) ≤ ‖z‖ ^ P.natDegree / 2 := by
    rw [e]
    have : 2 * C ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith
  linarith

namespace Growth
variable {P : ℂ[X]} {R : ℝ} (g : Growth P R)
include g

lemma double (hd : 2 ≤ P.natDegree) {z : ℂ} (hz : R ≤ ‖z‖) : 2 * ‖z‖ ≤ ‖P.eval z‖ := by
  have h4 := g.four.trans hz
  have h1 : ‖z‖ ^ 2 ≤ ‖z‖ ^ P.natDegree := pow_le_pow_right₀ (by linarith) hd
  have h2 := g.low z hz
  nlinarith

lemma iter (hd : 2 ≤ P.natDegree) {z : ℂ} (hz : R ≤ ‖z‖) (n : ℕ) :
    2 ^ n * ‖z‖ ≤ ‖(fun x => P.eval x)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h2 : R ≤ ‖(fun x => P.eval x)^[n] z‖ := by nlinarith [norm_nonneg z]
    have := g.double hd h2
    rw [pow_succ]; nlinarith

/-- The iterates grow at least like powers. -/
lemma iter_pow (hd : 2 ≤ P.natDegree) {z : ℂ} (hz : R ≤ ‖z‖) (n : ℕ) :
    2 * (‖z‖ / 2) ^ P.natDegree ^ n ≤ ‖(fun x => P.eval x)^[n] z‖ := by
  induction n with
  | zero => simp only [pow_zero, pow_one, Function.iterate_zero, id]; linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set y := (fun x => P.eval x)^[n] z
    have hy : R ≤ ‖y‖ := by
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := g.iter hd hz n
      nlinarith [norm_nonneg z]
    refine le_trans ?_ (g.low y hy)
    have h2 : (2 * (‖z‖ / 2) ^ P.natDegree ^ n) ^ P.natDegree ≤ ‖y‖ ^ P.natDegree :=
      pow_le_pow_left₀ (by positivity) ih _
    rw [mul_pow, ← pow_mul, ← pow_succ] at h2
    have h3 : (4 : ℝ) ≤ 2 ^ P.natDegree := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
    have h4 : 0 ≤ (‖z‖ / 2) ^ P.natDegree ^ (n + 1) := by positivity
    nlinarith

lemma tendsto (hd : 2 ≤ P.natDegree) {z : ℂ} (hz : R ≤ ‖z‖) :
    Tendsto (fun n => ‖(fun x => P.eval x)^[n] z‖) atTop atTop := by
  have h4 := g.four.trans hz
  refine tendsto_atTop_mono (g.iter hd hz) ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (by linarith)

lemma lt_of_mem (hd : 2 ≤ P.natDegree) {z : ℂ} (hz : z ∈ filled P) : ‖z‖ < R := by
  by_contra h
  obtain ⟨C, hC⟩ := mem_filled_iff.1 hz
  obtain ⟨n, hn⟩ := ((g.tendsto hd (not_lt.1 h)).eventually_gt_atTop C).exists
  exact absurd (hC n) (not_le.2 hn)

omit g in
/-- Escape means that some iterate passes the radius. -/
lemma _root_.WidomJulia.exists_iter (R : ℝ) {z : ℂ} (hz : z ∉ filled P) :
    ∃ n, R < ‖(fun x => P.eval x)^[n] z‖ := by
  by_contra h
  push Not at h
  exact hz (mem_filled_iff.2 ⟨R, h⟩)

end Growth

/-- The domain `{|Pᴺ z| > R}`. -/
def dom (P : ℂ[X]) (R : ℝ) (N : ℕ) : Set ℂ := {z | R < ‖(fun x => P.eval x)^[N] z‖}

lemma isOpen_dom (P : ℂ[X]) (R : ℝ) (N : ℕ) : IsOpen (dom P R N) :=
  isOpen_lt continuous_const (P.continuous.iterate N).norm

lemma dom_eval {P : ℂ[X]} {R : ℝ} (g : Growth P R) (hd : 2 ≤ P.natDegree) {N : ℕ} {z : ℂ}
    (hz : z ∈ dom P R N) : P.eval z ∈ dom P R N := by
  have h1 : R < ‖(fun x => P.eval x)^[N] z‖ := hz
  change R < ‖(fun x => P.eval x)^[N] (P.eval z)‖
  rw [← Function.iterate_succ_apply (fun x => P.eval x), Function.iterate_succ_apply']
  have := g.double hd h1.le
  linarith [g.four]

lemma dom_iter {P : ℂ[X]} {R : ℝ} (g : Growth P R) (hd : 2 ≤ P.natDegree) {N : ℕ} {z : ℂ}
    (hz : z ∈ dom P R N) (n : ℕ) : (fun x => P.eval x)^[n] z ∈ dom P R N := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact dom_eval g hd ih

lemma dom_mono {P : ℂ[X]} {R : ℝ} (g : Growth P R) (hd : 2 ≤ P.natDegree) {N M : ℕ}
    (hNM : N ≤ M) : dom P R N ⊆ dom P R M := by
  intro z hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have h1 : R < ‖(fun x => P.eval x)^[N] z‖ := hz
  change R < ‖(fun x => P.eval x)^[N + k] z‖
  rw [add_comm, Function.iterate_add_apply]
  have h2 := g.iter hd h1.le k
  have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith [g.four]

lemma dom_not_filled {P : ℂ[X]} {R : ℝ} (g : Growth P R) (hd : 2 ≤ P.natDegree) {N : ℕ} {z : ℂ}
    (hz : z ∈ dom P R N) : z ∉ filled P := fun h =>
  absurd (g.lt_of_mem hd ((iterate_mem_filled N).2 h)) (not_lt.2 (le_of_lt hz))

lemma far_mem_dom {P : ℂ[X]} {R : ℝ} (g : Growth P R) (hd : 2 ≤ P.natDegree) {N : ℕ} {z : ℂ}
    (hz : R < ‖z‖) : z ∈ dom P R N := dom_mono g hd (Nat.zero_le N) (show z ∈ dom P R 0 from hz)

/-- The Julia set is backward invariant. -/
lemma mem_julia_of_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} (h : P.eval z ∈ julia P) :
    z ∈ julia P := by
  have hopen : 𝓝 (P.eval z) ≤ map (fun x => P.eval x) (𝓝 z) := by
    rcases (P.differentiable.analyticAt z).eventually_constant_or_nhds_le_map_nhds with h1 | h1
    · exfalso
      have h2 : P - C (P.eval z) = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        have h3 : {x | P.eval x = P.eval z}.Infinite := infinite_of_mem_nhds z h1
        exact h3.mono fun x hx => by simp [IsRoot, show P.eval x = P.eval z from hx]
      rw [sub_eq_zero.1 h2, natDegree_C] at hd
      omega
    · exact h1
  constructor
  · rw [mem_closure_iff_nhds]
    intro t ht
    have h1 : (fun x => P.eval x) '' t ∈ 𝓝 (P.eval z) := hopen (image_mem_map ht)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxK⟩ := mem_closure_iff_nhds.1 h.1 _ h1
    exact ⟨x, hx, eval_mem_filled.1 hxK⟩
  · intro hint
    refine h.2 ?_
    have h1 := hopen (image_mem_map (mem_interior_iff_mem_nhds.1 hint))
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset h1 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact eval_mem_filled.2 hx

/-- The exterior coordinate on `{|Pᴺ z| > R}`. -/
structure Coord (P : ℂ[X]) (R : ℝ) (N : ℕ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (dom P R N)
  eq : ∀ z ∈ dom P R N, φ (P.eval z) = φ z ^ P.natDegree
  lim : Tendsto (fun z => φ z - z) (cobounded ℂ) (𝓝 0)

/-- If `φ(z)/z → 1` and `φ ∘ P = φ^d`, for centred `P`, then `φ(z) - z → 0`. -/
lemma lim_of_ratio {P : ℂ[X]} (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) {R : ℝ} (g : Growth P R) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ {z | R < ‖z‖})
    (heq : ∀ z : ℂ, R < ‖z‖ → φ (P.eval z) = φ z ^ P.natDegree)
    (hr : Tendsto (fun z => φ z / z) (cobounded ℂ) (𝓝 1)) :
    Tendsto (fun z => φ z - z) (cobounded ℂ) (𝓝 0) := by
  have hR0 : 0 < R := by linarith [g.four]
  -- `φ(z) - z` is bounded near infinity
  obtain ⟨C, S, hS⟩ : ∃ C S : ℝ, ∀ z : ℂ, S ≤ ‖z‖ → ‖φ z - z‖ ≤ C := by
    have hH : DifferentiableOn ℂ (RUBIN55.HH φ) (ball 0 R⁻¹) := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (ball_mem_nhds (0 : ℂ) (inv_pos.2 hR0))]
      constructor
      · intro z hz
        have hz0 : z ≠ 0 := hz.2
        have h2 : DifferentiableAt ℂ (fun z => φ z⁻¹) z :=
          DifferentiableAt.comp z (hφ.differentiableAt ((isOpen_ext R).mem_nhds
            (lt_inv_norm hR0 hz0 (by simpa using hz.1)))) (differentiableAt_inv hz0)
        refine ((differentiableAt_id.mul h2).congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
        have hy' : y ≠ 0 := hy
        simp [RUBIN55.HH, hy']
      · rw [continuousAt_iff_punctured_nhds]
        have h1 : RUBIN55.HH φ 0 = 1 := by simp [RUBIN55.HH]
        rw [h1]
        refine (hr.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz0 : z ≠ 0 := hz
        simp only [Function.comp, RUBIN55.HH, hz0, ite_false, div_inv_eq_mul]; ring
    have h1 : (fun u => RUBIN55.HH φ u - RUBIN55.HH φ 0) =O[𝓝 0] fun u => u - 0 :=
      (hH.differentiableAt (ball_mem_nhds _ (inv_pos.2 hR0))).isBigO_sub
    obtain ⟨C, hC⟩ := h1.bound
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hC
    refine ⟨C, δ⁻¹ + 1, fun z hz => ?_⟩
    have hz1 : δ⁻¹ < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans hz1)
    have h2 := hb z⁻¹ (by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ hz1)
    simp only [RUBIN55.HH, inv_eq_zero, hz0, ite_false, inv_inv, ite_true, sub_zero] at h2
    have h3 : φ z - z = z * (z⁻¹ * φ z - 1) := by field_simp
    rw [h3, norm_mul]
    calc ‖z‖ * ‖z⁻¹ * φ z - 1‖ ≤ ‖z‖ * (C * ‖z⁻¹‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = C := by rw [norm_inv]; field_simp [norm_ne_zero_iff.2 hz0]
  obtain ⟨C', hC'0, hC'⟩ := poly_tail hP hd hc
  set d := P.natDegree with hdd
  -- the sum of powers of the ratio stays away from zero
  have hsum : Tendsto (fun z => ∑ i ∈ Finset.range d, (φ z / z) ^ i) (cobounded ℂ) (𝓝 (d : ℂ)) := by
    have := tendsto_finsetSum (Finset.range d) fun i _ => hr.pow i
    simpa using this
  have hsum1 : ∀ᶠ z : ℂ in cobounded ℂ, 1 < ‖∑ i ∈ Finset.range d, (φ z / z) ^ i‖ := by
    refine hsum.norm.eventually_const_lt ?_
    rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 < d)
  have hz3 : Tendsto (fun z : ℂ => (|C| + C') / ‖z‖) (cobounded ℂ) (𝓝 0) :=
    tendsto_norm_cobounded_atTop.const_div_atTop _
  refine squeeze_zero_norm' ?_ hz3
  filter_upwards [hsum1, tendsto_norm_cobounded_atTop.eventually_gt_atTop (max R S)] with z h1 h2
  have hzR : R < ‖z‖ := (le_max_left _ _).trans_lt h2
  have hzS : S ≤ ‖z‖ := (le_max_right _ _).trans h2.le
  have h4 := g.four
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hzn : 0 < ‖z‖ := by linarith
  have hP2 := g.double hd hzR.le
  have e1 : φ z ^ d - z ^ d = (φ (P.eval z) - P.eval z) + (P.eval z - z ^ d) := by
    rw [heq z hzR]; ring
  have h5 : ‖φ z ^ d - z ^ d‖ ≤ (|C| + C') * ‖z‖ ^ (d - 2) := by
    rw [e1]
    have h6 : (1 : ℝ) ≤ ‖z‖ ^ (d - 2) := one_le_pow₀ (by linarith)
    calc _ ≤ ‖φ (P.eval z) - P.eval z‖ + ‖P.eval z - z ^ d‖ := norm_add_le _ _
      _ ≤ |C| + C' * ‖z‖ ^ (d - 2) := add_le_add ((hS _ (by linarith)).trans (le_abs_self C))
          (hC' z (by linarith))
      _ ≤ _ := by nlinarith [abs_nonneg C]
  have e2 : φ z ^ d - z ^ d = z ^ (d - 2) * (z * (∑ i ∈ Finset.range d, (φ z / z) ^ i) * (φ z - z)) := by
    have h6 : z ^ d = z ^ (d - 2) * z * z := by rw [mul_assoc, ← sq, ← pow_add]; congr 1; omega
    have h7 := geom_sum_mul (φ z / z) d
    have h8 : φ z ^ d - z ^ d = z ^ d * ((φ z / z) ^ d - 1) := by
      rw [div_pow]; field_simp
    rw [h8, ← h7, h6]; field_simp
  rw [e2, norm_mul, norm_mul, norm_mul, norm_pow] at h5
  have h9 : 0 < ‖z‖ ^ (d - 2) := by positivity
  rw [mul_comm (|C| + C')] at h5
  have h10 := le_of_mul_le_mul_left h5 h9
  rw [le_div_iff₀ hzn]
  calc ‖φ z - z‖ * ‖z‖ = ‖z‖ * 1 * ‖φ z - z‖ := by ring
    _ ≤ ‖z‖ * ‖∑ i ∈ Finset.range d, (φ z / z) ^ i‖ * ‖φ z - z‖ := by gcongr
    _ ≤ _ := h10

/-- **Existence of the exterior coordinate** when the Julia set is connected. -/
theorem exists_coord {P : ℂ[X]} (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) (hJ : IsConnected (julia P)) {R : ℝ} (g : Growth P R)
    (N : ℕ) : ∃ φ, Coord P R N φ := by
  obtain ⟨q, hq⟩ := hJ.nonempty
  have h4 := g.four
  set d := P.natDegree with hdd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  -- the domain has positive distance from the Julia set
  have hcl : ∀ z ∈ julia P, ‖(fun x => P.eval x)^[N] z‖ < R := by
    intro z hz
    by_contra hcon
    have h1 : R ≤ ‖(fun x => P.eval x)^[N] z‖ := not_lt.1 hcon
    have h2 : (fun x => P.eval x)^[N + 1] z ∈ {y : ℂ | R < ‖y‖} := by
      rw [Function.iterate_succ_apply']
      exact show R < _ by linarith [g.double hd h1]
    have h3 : (fun x => P.eval x)^[N + 1] ⁻¹' {y : ℂ | R < ‖y‖} ∈ 𝓝 z :=
      ((isOpen_ext R).preimage (P.continuous.iterate (N + 1))).mem_nhds h2
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hz.1 _ h3
    have h5 : R < ‖(fun x => P.eval x)^[N + 1] y‖ := hy1
    exact absurd (g.lt_of_mem hd ((iterate_mem_filled (N + 1)).2 hy2)) (not_lt.2 h5.le)
  have hJcl : IsClosed (julia P) := isClosed_frontier
  have hJb : IsBounded (julia P) := by
    refine isBounded_closedBall.subset (?_ : julia P ⊆ closedBall 0 R)
    intro z hz
    exact (closure_minimal (fun y hy => by simpa using (g.lt_of_mem hd hy).le) isClosed_closedBall) hz.1
  have hJcomp : IsCompact (julia P) := isCompact_of_isClosed_isBounded hJcl hJb
  obtain ⟨ε, hε, hεJ⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ dom P R N, 2 * ε ≤ infDist z (julia P) := by
    obtain ⟨δ, hδ, hthick⟩ := hJcomp.exists_thickening_subset_open
      (isOpen_lt (P.continuous.iterate N).norm continuous_const) hcl
    refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : z ∈ thickening δ (julia P) := by
      rw [mem_thickening_iff_infDist_lt hJ.nonempty]; linarith
    have h2 : ‖(fun x => P.eval x)^[N] z‖ < R := hthick h1
    exact absurd (show R < _ from hz) (not_lt.2 h2.le)
  -- the logarithm of `(P z - q) / (z - q)^d`
  have hPq : (P - C q).Monic := hP.sub_of_left (by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero]
    exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < P.natDegree)))
  have hPqd : (P - C q).natDegree = d := natDegree_sub_C
  have hsp : (P - C q).Splits := IsAlgClosed.splits _
  have hprod : ∀ z, P.eval z - q = ((P - C q).roots.map fun a => z - a).prod := fun z => by
    have h1 := hsp.eq_prod_roots
    rw [hPq.leadingCoeff, C_1, one_mul] at h1
    have h2 := congrArg (fun p => Polynomial.eval z p) h1
    simp only [eval_sub, eval_C] at h2
    rw [h2, eval_multiset_prod, Multiset.map_map]
    simp
  have hcard : Multiset.card (P - C q).roots = d := by rw [← hsp.natDegree_eq_card_roots, hPqd]
  obtain ⟨l, hl, hle, hlt⟩ := exists_log_prod hJ.isPreconnected hε hq (P - C q).roots fun a ha => by
    refine mem_julia_of_eval hd ?_
    have h1 : (P - C q).eval a = 0 := (mem_roots'.1 ha).2
    rw [eval_sub, eval_C, sub_eq_zero] at h1
    rwa [h1]
  have hsubε : ∀ z ∈ dom P R N, ε < infDist z (julia P) := fun z hz => by linarith [hεJ z hz]
  have hleP : ∀ z ∈ dom P R N, (z - q) ^ d * Complex.exp (l z) = P.eval z - q := fun z hz => by
    have h1 : z - q ≠ 0 := by
      intro h0
      have : infDist z (julia P) = 0 := by rw [sub_eq_zero.1 h0]; exact infDist_zero_of_mem hq
      linarith [hsubε z hz]
    rw [hle z (hsubε z hz), hcard, hprod z]; field_simp
  -- it is bounded on the domain
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z ∈ dom P R N, ‖l z‖ ≤ B := by
    have h1 : ∀ᶠ z : ℂ in cobounded ℂ, ‖l z‖ ≤ 1 := by
      have := hlt.norm
      rw [norm_zero] at this
      exact this.eventually_le_const one_pos
    rw [← comap_norm_atTop] at h1
    obtain ⟨s, hs, hsub⟩ := h1
    obtain ⟨r, hr⟩ := mem_atTop_sets.1 hs
    have hcomp : IsCompact (closedBall (0 : ℂ) r ∩ {z | 2 * ε ≤ infDist z (julia P)}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hl.continuousOn.mono fun z hz =>
      show ε < infDist z (julia P) by
        have : 2 * ε ≤ infDist z (julia P) := hz.2
        linarith)
    refine ⟨max B 1, fun z hz => ?_⟩
    rcases le_total ‖z‖ r with h2 | h2
    · exact (hB z ⟨by simpa using h2, hεJ z hz⟩).trans (le_max_left _ _)
    · exact (show ‖l z‖ ≤ 1 from hsub (hr _ h2)).trans (le_max_right _ _)
  have hsumB : ∀ B : ℝ, Summable fun n : ℕ => B * (1 / (d : ℝ)) ^ (n + 1) := fun B =>
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hd1))).mul_left B
  let f : ℕ → ℂ → ℂ := fun n z => l ((fun x => P.eval x)^[n] z) / (d : ℂ) ^ (n + 1)
  have hfb : ∀ (B : ℝ) (n : ℕ) (z : ℂ), ‖l ((fun x => P.eval x)^[n] z)‖ ≤ B →
      ‖f n z‖ ≤ B * (1 / (d : ℝ)) ^ (n + 1) := fun B n z hz => by
    simp only [f]
    rw [norm_div, norm_pow, Complex.norm_natCast, one_div, inv_pow, ← div_eq_mul_inv]
    gcongr
  have hfsum : ∀ z ∈ dom P R N, Summable fun n => f n z := fun z hz =>
    Summable.of_norm_bounded (hsumB B) fun n => hfb B n z (hB _ (dom_iter g hd hz n))
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  refine ⟨fun z => (z - q) * Complex.exp (∑' n, f n z), ?_, fun z hz => ?_, ?_⟩
  · refine (differentiableOn_id.sub_const q).mul (DifferentiableOn.cexp ?_)
    refine Complex.differentiableOn_tsum_of_summable_norm (hsumB B) (fun n => ?_)
      (isOpen_dom P R N) fun n z hz => hfb B n z (hB _ (dom_iter g hd hz n))
    refine DifferentiableOn.div_const (hl.comp (P.differentiable.iterate n).differentiableOn
      fun z hz => hsubε _ (dom_iter g hd hz n)) _
  · -- the functional equation
    try simp only
    have h1 : (d : ℂ) * ∑' n, f n z = l z + ∑' n, f n (P.eval z) := by
      rw [(hfsum z hz).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
      congr 1
      · simp only [f, Function.iterate_zero, id, zero_add, pow_one]; field_simp
      · refine tsum_congr fun n => ?_
        simp only [f, Function.iterate_succ_apply]
        rw [pow_succ (d : ℂ) (n + 1)]; field_simp
    rw [mul_pow, ← Complex.exp_nat_mul, h1, Complex.exp_add, ← mul_assoc, hleP z hz]
  · refine lim_of_ratio hP hd hc g ?_ ?_ ?_
    · refine DifferentiableOn.mono (t := dom P R N) ?_ fun z hz => far_mem_dom g hd hz
      refine (differentiableOn_id.sub_const q).mul (DifferentiableOn.cexp ?_)
      refine Complex.differentiableOn_tsum_of_summable_norm (hsumB B) (fun n => ?_)
        (isOpen_dom P R N) fun n z hz => hfb B n z (hB _ (dom_iter g hd hz n))
      refine DifferentiableOn.div_const (hl.comp (P.differentiable.iterate n).differentiableOn
        fun z hz => hsubε _ (dom_iter g hd hz n)) _
    · intro z hzR
      have hz : z ∈ dom P R N := far_mem_dom g hd hzR
      have h1 : (d : ℂ) * ∑' n, f n z = l z + ∑' n, f n (P.eval z) := by
        rw [(hfsum z hz).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
        congr 1
        · simp only [f, Function.iterate_zero, id, zero_add, pow_one]; field_simp
        · refine tsum_congr fun n => ?_
          simp only [f, Function.iterate_succ_apply]
          rw [pow_succ (d : ℂ) (n + 1)]; field_simp
      rw [mul_pow, ← Complex.exp_nat_mul, h1, Complex.exp_add, ← mul_assoc, hleP z hz]
    · have hS : Tendsto (fun z => ∑' n, f n z) (cobounded ℂ) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        have h1 : ∀ᶠ z : ℂ in cobounded ℂ, ‖l z‖ ≤ η / 2 := by
          have := hlt.norm
          rw [norm_zero] at this
          exact this.eventually_le_const (by positivity)
        rw [← comap_norm_atTop] at h1
        obtain ⟨s, hs, hsub⟩ := h1
        obtain ⟨r, hr⟩ := mem_atTop_sets.1 hs
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max r R)] with z hz
        have h2 : ∀ n, ‖f n z‖ ≤ η / 2 * (1 / (d : ℝ)) ^ (n + 1) := fun n => hfb _ n z (by
          refine hsub (hr _ ?_)
          have h3 := g.iter hd ((le_max_right _ _).trans hz) n
          have h5 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          have h6 := (le_max_left r R).trans hz
          nlinarith [norm_nonneg z])
        rw [dist_zero_right]
        refine (tsum_of_norm_bounded (hsumB (η / 2)).hasSum h2).trans_lt ?_
        have h7 : ∑' n : ℕ, η / 2 * (1 / (d : ℝ)) ^ (n + 1) ≤ η / 2 * 1 := by
          rw [tsum_mul_left]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [pow_succ]
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
            ((div_lt_one (by linarith)).2 hd1)]
          have h8 : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have h9 : 0 < 1 - 1 / (d : ℝ) := by
            rw [sub_pos, div_lt_one (by linarith)]; exact hd1
          rw [inv_mul_le_iff₀ h9, mul_one, one_div]
          have : (d : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h8
          linarith
        linarith
      have h1 : Tendsto (fun z : ℂ => (1 - q * z⁻¹) * Complex.exp (∑' n, f n z)) (cobounded ℂ)
          (𝓝 ((1 - q * 0) * Complex.exp 0)) :=
        (tendsto_const_nhds.sub (tendsto_inv₀_cobounded.const_mul q)).mul
          ((Complex.continuous_exp.tendsto 0).comp hS)
      rw [mul_zero, sub_zero, Complex.exp_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 hz
      field_simp

end WidomJulia

#print axioms WidomJulia.exists_coord
