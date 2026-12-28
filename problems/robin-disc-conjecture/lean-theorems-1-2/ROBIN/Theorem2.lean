import ROBIN.Positive
import ROBIN.DiscBessel
open MeasureTheory Set Metric
open scoped Real ENNReal Nat

/-! Theorem 2. The only facts used about `J₀, J₁` are their series and `J₀ = J₁' + J₁/x`. -/
namespace RobinDisc

lemma J1_eq (x : ℝ) : J1 x = x / 2 * G 1 (x^2/4) := by
  rw [J1, G, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [gc, show x^2/4 = (x/2)^2 by ring, ← pow_mul]; ring

lemma J1_hasDerivAt (x : ℝ) : HasDerivAt J1 (Pf (x^2/4) / 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => x^2/4) (x/2) x :=
    ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by push_cast; ring)
  have h2 := ((hasDerivAt_id x).div_const 2).mul ((G_hasDerivAt 1 (x^2/4)).comp x h1)
  rw [show J1 = fun x => x / 2 * G 1 (x^2/4) from funext J1_eq]
  refine h2.congr_deriv ?_
  have r := G_rec (x^2/4)
  simp only [id, Function.comp, Pf]; linear_combination -r

/-- `G 0 = J₀` stays positive up to and including the first zero of `J₁'`. -/
lemma G_pos {c : ℝ} (hz : Pf c = 0) (hlt : ∀ t, 0 ≤ t → t < c → 0 < Pf t) :
    (∀ t ∈ Icc 0 c, 0 < G 0 t) ∧ ∀ t ∈ Icc 0 c, 0 < G 1 t := by
  have key : ∀ t ∈ Icc 0 c, 0 < G 1 t := by
    rintro t ⟨h0, h1⟩
    rcases h0.eq_or_lt with rfl | h0
    · rw [G_zero]; norm_num
    · set x := 2 * √t
      have hx : 0 < x := by have := Real.sqrt_pos.2 h0; positivity
      have hxt : x^2/4 = t := by
        have := Real.sq_sqrt h0.le
        simp only [x, mul_pow]; linarith
      have mono : StrictMonoOn J1 (Icc 0 x) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
          (fun y _ => (J1_hasDerivAt y).continuousAt.continuousWithinAt) fun y hy => ?_
        rw [interior_Icc] at hy
        rw [(J1_hasDerivAt y).deriv]
        have : y^2/4 < c := by
          refine lt_of_lt_of_le ?_ h1
          rw [← hxt]; nlinarith [hy.1, hy.2]
        have := hlt (y^2/4) (by positivity) this
        positivity
      have := mono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
      rw [J1_eq, J1_eq, hxt, zero_div, zero_mul] at this
      exact pos_of_mul_pos_right this (by positivity)
  refine ⟨fun t ht => ?_, key⟩
  have h1 := key t ht
  have h2 : 0 ≤ Pf t := by
    rcases ht.2.eq_or_lt with rfl | h
    · exact hz.ge
    · exact (hlt t ht.1 h).le
  unfold Pf at h2; linarith

/-- `F(Ω;α)/α` is non-increasing in the only case we need: a strict lower bound `α/2` at `α`
passes to every smaller positive parameter. -/
lemma above_down {Ω : Set ℂ} {α α' : ℝ} (h0 : 0 < α') (h1 : α' ≤ α)
    (h : ((α/2 : ℝ) : EReal) < FE Ω α) : ((α'/2 : ℝ) : EReal) < FE Ω α' := by
  obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hd1 := EReal.coe_lt_coe_iff.1 hd1
  have ha : 0 < α := h0.trans_le h1
  have hl0 : 0 < α'/α := by positivity
  have hl1 : α'/α ≤ 1 := (div_le_one ha).2 h1
  refine lt_of_lt_of_le (b := ((α'/α*d : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 ?_)
    (le_iInf fun ⟨u, hu, hpos⟩ => EReal.coe_le_coe_iff.2 ?_)
  · calc α'/2 = α'/α*(α/2) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hd1 hl0
  · have q : d ≤ quot Ω α u := EReal.coe_le_coe_iff.1 (hd2.le.trans
      (iInf_le (fun u : {u : ℂ → ℝ // Adm Ω u} => (quot Ω α u.1 : EReal)) ⟨u, hu, hpos⟩))
    refine (mul_le_mul_of_nonneg_left q hl0.le).trans ?_
    dsimp only
    rw [quot, quot, energy, energy, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have e : α'/α * (α / perimeter Ω * ∫ z in frontier Ω, u z ^ 2 ∂μH[1]) =
        α' / perimeter Ω * ∫ z in frontier Ω, u z ^ 2 ∂μH[1] := by field_simp
    rw [mul_add, e]
    have : 0 ≤ ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    nlinarith

lemma first_zero : ∃ c : ℝ, 0.8471 < c ∧ c < 0.8479 ∧ IsFirstPosZero (deriv J1) (2 * √c) ∧
    Pf c = 0 ∧ ∀ t, 0 ≤ t → t < c → 0 < Pf t := by
  obtain ⟨c, c1, c2, hz, hlt⟩ := exists_first_zero
  have hc : 0 < c := by linarith
  have hs := Real.sq_sqrt hc.le
  have hs0 := Real.sqrt_pos.2 hc
  refine ⟨c, c1, c2, ⟨by positivity, ?_, fun x h0 h1 => ?_⟩, hz, hlt⟩
  · rw [(J1_hasDerivAt _).deriv, show (2*√c)^2/4 = c by rw [mul_pow, hs]; ring, hz, zero_div]
  · rw [(J1_hasDerivAt x).deriv]
    have := hlt (x^2/4) (by positivity) (by nlinarith)
    positivity

theorem theorem2 : Theorem2 := by
  obtain ⟨c, c1, c2, hj, hz, hlt⟩ := first_zero
  have hp := Real.pi_pos
  have hc : 0 < c := by linarith
  obtain ⟨p0, p1⟩ := G_pos hz hlt
  have hj2 : 2*π*(2*√c)^2 = 8*π*c := by rw [mul_pow, Real.sq_sqrt hc.le]; ring
  have hbc : bf c = 4*c := by
    have h0 := (p0 c ⟨hc.le, le_rfl⟩).ne'
    have : G 1 c = 2 * G 0 c := by unfold Pf at hz; linarith
    rw [bf, this]; field_simp; ring
  have small : ∀ α, 0 < α → α < 8*π*c → ((α/2 : ℝ) : EReal) < FE (ball 0 1) α := by
    intro α ha hl
    have hcont : ContinuousOn bf (Icc 0 c) :=
      ContinuousOn.div (Continuous.continuousOn (by have := G_cont 1; fun_prop))
        (G_cont 0).continuousOn fun t ht => (p0 t ht).ne'
    have hm : α/(2*π) ∈ Ioo (bf 0) (bf c) := by
      rw [hbc]
      refine ⟨by rw [bf]; simp; positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]; linarith
    obtain ⟨t, ht, hbt⟩ := intermediate_value_Ioo hc.le hcont hm
    have e : α = 2*π*bf t := by rw [hbt]; field_simp
    have hex := disc_exact ht.1.le fun x hx => p0 x ⟨hx.1, hx.2.trans ht.2.le⟩
    have g0 := p0 t ⟨ht.1.le, ht.2.le⟩
    rw [e, hex, EReal.coe_lt_coe_iff]
    have hP := hlt t ht.1.le ht.2
    have : bf t < 4*t := by
      rw [bf, div_lt_iff₀ g0]
      unfold Pf at hP
      nlinarith [mul_pos ht.1 hP]
    nlinarith
  have large : ∀ α, 0 < α → ((α/2 : ℝ) : EReal) < FE (ball 0 1) α → α < 8*π*c := by
    intro α ha h
    by_contra hcon
    have h' := above_down (by positivity : 0 < 8*π*c) (not_lt.1 hcon) h
    have hex := disc_exact hc.le p0
    rw [hbc, show 2*π*(4*c) = 8*π*c by ring] at hex
    rw [hex, EReal.coe_lt_coe_iff] at h'
    linarith
  refine ⟨2*√c, hj, fun α ha => ?_⟩
  rw [hj2]
  exact ⟨m_le ha, ⟨large α ha, small α ha⟩, fun h => (beaten ha (small α ha h)).2⟩

/-- The threshold `α* = 2π j'²` lies between `21.28` and `21.32`. -/
theorem alphaStar_bounds {j : ℝ} (hj : IsFirstPosZero (deriv J1) j) :
    21.28 < 2*π*j^2 ∧ 2*π*j^2 < 21.32 := by
  obtain ⟨c, c1, c2, hc, -, -⟩ := first_zero
  have e : j = 2*√c := by
    rcases lt_trichotomy j (2*√c) with h | h | h
    · exact absurd hj.2.1 (hc.2.2 j hj.1 h)
    · exact h
    · exact absurd hc.2.1 (hj.2.2 _ hc.1 h)
  rw [e, mul_pow, Real.sq_sqrt (by linarith)]
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

end RobinDisc

#print axioms RobinDisc.theorem2
#print axioms RobinDisc.alphaStar_bounds
