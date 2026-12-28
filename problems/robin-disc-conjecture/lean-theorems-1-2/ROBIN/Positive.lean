import ROBIN.Triangle
import ROBIN.Disc
open MeasureTheory Set Metric
open scoped Real ENNReal

/-! Thin triangles for `α > 0`, trial functions `x^(n+1)`. Section 1.1 is the case `n = 0`. -/
namespace RobinDisc
variable {h : ℝ}

lemma FE_le {Ω : Set ℂ} {α : ℝ} {u : ℂ → ℝ} (hu : Adm Ω u) : FE Ω α ≤ (quot Ω α u : EReal) :=
  iInf_le (fun u : {u : ℂ → ℝ // Adm Ω u} => (quot Ω α u.1 : EReal)) ⟨u, hu⟩

lemma tri_quot_pow (hh : 0 < h) {α : ℝ} (ha : 0 < α) (n : ℕ) :
    Adm (tri h) (fun z => z.re ^ (n+1)) ∧ quot (tri h) α (fun z => z.re ^ (n+1)) ≤
      (n+2) * (h*(n+1) + α/(2*n+3) + α*h) := by
  set s := √(1 + h^2) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have q : ∫ z in tri h, (z.re ^ (n+1)) ^ 2 = h/(n+2) := by
    rw [tri_integral hh (fun x => (x^(n+1))^2) (by fun_prop)]
    have : ∀ x : ℝ, (x^(n+1))^2 * x = x^(2*n+3) := fun x => by ring
    simp_rw [this]
    rw [integral_pow]; push_cast
    field_simp; simp; ring
  have en := tri_energy hh (α / perimeter (tri h)) (fun x => x^(n+1)) (fun x => (n+1)*x^n)
    (fun x => by simpa using hasDerivAt_pow (n+1) x) (by fun_prop)
  have i1 : ∫ x in (0:ℝ)..1, (((n:ℝ)+1)*x^n)^2 * x = ((n:ℝ)+1)/2 := by
    have : ∀ x : ℝ, (((n:ℝ)+1)*x^n)^2 * x = ((n:ℝ)+1)^2 * x^(2*n+1) := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast
    field_simp; simp; ring
  have i2 : ∫ x in (0:ℝ)..1, (x^(n+1))^2 = 1/(2*(n:ℝ)+3) := by
    have : ∀ x : ℝ, (x^(n+1))^2 = x^(2*n+2) := fun x => by ring
    simp_rw [this]
    rw [integral_pow]; push_cast
    simp; ring
  rw [i1, i2, tri_perimeter hh, ← hsdef] at en
  refine ⟨⟨Complex.reCLM.contDiff.pow (n+1), by rw [q]; positivity⟩, ?_⟩
  rw [quot, q, tri_area hh, tri_perimeter hh, ← hsdef, en]
  have hp : 0 < 2*s + 2*h := by positivity
  have b1 : α / (2*s+2*h) * (2*s*(1/(2*n+3)) + 2*h*1^2) ≤ α/(2*n+3) + α*h := by
    have x1 : α / (2*s+2*h) * (2*s) ≤ α := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith
    have x2 : α / (2*s+2*h) * 2 ≤ α := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith
    have x3 := mul_le_mul_of_nonneg_right x1 (by positivity : (0:ℝ) ≤ 1/(2*n+3))
    have x4 := mul_le_mul_of_nonneg_right x2 hh.le
    calc _ = α / (2*s+2*h) * (2*s) * (1/(2*n+3)) + α / (2*s+2*h) * 2 * h := by ring
      _ ≤ α * (1/(2*n+3)) + α * h := add_le_add x3 x4
      _ = _ := by ring
  have e : ∀ E : ℝ, h * (E / (h/(n+2))) = (n+2) * E := fun E => by field_simp
  simp only [one_pow] at b1 ⊢
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- Thin triangles get below every number larger than `α/2`. -/
lemma tri_below {α c : ℝ} (ha : 0 < α) (hc : α/2 < c) :
    ∃ h : ℝ, 0 < h ∧ FE (tri h) α < (c : EReal) := by
  set d := c - α/2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (α/d)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : α < n*d := (div_lt_iff₀ hd0).1 hn
  set K := ((n:ℝ)+2)*(n+1+α) with hK
  have hK0 : 0 < K := by positivity
  have hh : 0 < d/(4*K) := by positivity
  obtain ⟨ad, hq⟩ := tri_quot_pow hh ha n
  refine ⟨d/(4*K), hh, (FE_le ad).trans_lt (EReal.coe_lt_coe_iff.2 (hq.trans_lt ?_))⟩
  have e1 : ((n:ℝ)+2) * (d/(4*K)*(n+1) + α/(2*n+3) + α*(d/(4*K))) = K*(d/(4*K)) + α*((n+2)/(2*n+3)) := by
    rw [hK]; ring
  have e2 : K*(d/(4*K)) = d/4 := by field_simp
  have e3 : α*((n+2)/(2*n+3)) = α/2 + α/(2*(2*n+3)) := by field_simp; ring
  have e4 : α/(2*(2*n+3)) < d/2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [e1, e2, e3]; linarith

lemma adm_ball : ∃ u, Adm (ball 0 1) u := ⟨fun _ => 1, contDiff_const, by
  have := Real.pi_pos
  simpa [Measure.real, Complex.volume_ball] using this⟩

/-- `m(α) ≤ α/2` for `α > 0`. -/
lemma m_le {α : ℝ} (ha : 0 < α) : m α ≤ ((α/2 : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc => ?_
  obtain ⟨h, hh, hl⟩ := tri_below ha (EReal.coe_lt_coe_iff.1 hc)
  exact (iInf_le _ ⟨tri h, dom_tri hh⟩).trans hl.le

/-- If the disc is above `α/2`, a thin triangle beats it. -/
lemma beaten {α : ℝ} (ha : 0 < α) (hd : ((α/2 : ℝ) : EReal) < FE (ball 0 1) α) :
    (∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ F (tri h) α < F (ball 0 1) α ∧
      FE (tri h) α < FE (ball 0 1) α) ∧ ¬ DiscMinimises α := by
  rw [FE_eq_F_of_nonneg adm_ball ha.le] at hd
  obtain ⟨h, hh, hl⟩ := tri_below ha (EReal.coe_lt_coe_iff.1 hd)
  have hl' : F (tri h) α < F (ball 0 1) α := by
    rw [FE_eq_F_of_nonneg ⟨_, (tri_quot_pow hh ha 0).1⟩ ha.le] at hl
    exact EReal.coe_lt_coe_iff.1 hl
  rw [← FE_eq_F_of_nonneg adm_ball ha.le] at hl
  exact ⟨⟨h, hh, dom_tri hh, hl', hl⟩, fun H => absurd (H _ (dom_tri hh)) (not_le.2 hl)⟩

lemma disc_above {α : ℝ} (ha : 0 < α) (h2 : α < 2*π) : ((α/2 : ℝ) : EReal) < FE (ball 0 1) α := by
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (disc_lowerE α)
  have hp := Real.pi_pos
  have : α^2/(4*π) < α/2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- Section 1.1, with the larger range `0 < α < 2π`. -/
theorem section11_strong {α : ℝ} (ha : 0 < α) (h2 : α < 2*π) :
    (∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ F (tri h) α < F (ball 0 1) α ∧
      FE (tri h) α < FE (ball 0 1) α) ∧ ¬ DiscMinimises α := beaten ha (disc_above ha h2)

theorem section11 : Section11 := fun _ ha h =>
  section11_strong ha (h.trans (by linarith [Real.pi_pos]))

end RobinDisc

#print axioms RobinDisc.section11
