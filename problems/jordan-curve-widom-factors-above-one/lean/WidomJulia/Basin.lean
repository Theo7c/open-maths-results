import WidomJulia.Defs
import RUBIN55.Ext

/-! If `ψ` is a normalised conformal map of `|w| > 1` that carries `w ↦ w^d` to `P`, its image is
the basin of infinity of `P`. -/

open Set Filter MeasureTheory Polynomial Topology Bornology Metric

namespace WidomJulia

/-- `ψ` conjugates `w ^ d` on `|w| > 1` to `P`, is conformal there and tangent to the identity. -/
structure Boett (P : ℂ[X]) (d : ℕ) (ψ : ℂ → ℂ) : Prop where
  two : 2 ≤ d
  eq : ∀ w : ℂ, 1 < ‖w‖ → P.eval (ψ w) = ψ (w ^ d)
  diff : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}
  inj : InjOn ψ {w | 1 < ‖w‖}
  lim : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)
  fiber : ∀ z w : ℂ, 1 < ‖w‖ → P.eval z = ψ w → ∃ v : ℂ, 1 < ‖v‖ ∧ ψ v = z

lemma isOpen_ext (r : ℝ) : IsOpen {w : ℂ | r < ‖w‖} := isOpen_lt continuous_const continuous_norm

lemma mem_filled_iff {P : ℂ[X]} {z : ℂ} :
    z ∈ filled P ↔ ∃ C : ℝ, ∀ n : ℕ, ‖(fun x => P.eval x)^[n] z‖ ≤ C := by
  simp only [filled, mem_ofPred_eq, isBounded_iff_forall_norm_le, forall_mem_range]

lemma eval_mem_filled {P : ℂ[X]} {z : ℂ} : P.eval z ∈ filled P ↔ z ∈ filled P := by
  have h := Nat.range_of_succ (fun n : ℕ => (fun x => P.eval x)^[n] z)
  have e : (fun n : ℕ => (fun x => P.eval x)^[n] z) ∘ Nat.succ
      = fun n : ℕ => (fun x => P.eval x)^[n] (P.eval z) := by
    funext n; simp [Function.iterate_succ_apply]
  rw [e] at h
  simp only [filled, mem_ofPred_eq]
  rw [← h, isBounded_union]
  simp

lemma iterate_mem_filled {P : ℂ[X]} {z : ℂ} (n : ℕ) :
    (fun x => P.eval x)^[n] z ∈ filled P ↔ z ∈ filled P := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, eval_mem_filled]

/-- An injective holomorphic function on an open set has open image. -/
lemma isOpen_image_of_inj {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  rcases (hf.analyticAt (hU.mem_nhds hw)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ z in 𝓝[≠] w, f z = f w ∧ z ∈ U :=
      (h.and (hU.mem_nhds hw)).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz, hzw⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hzw (hi hz.2 hw hz.1)
  · exact h (image_mem_map (hU.mem_nhds hw))

/-- Every point far from `0` is a value of `ψ`. -/
lemma exists_cover {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖})
    (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)) (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, ∀ z : ℂ, C < ‖z‖ → ∃ w : ℂ, r < ‖w‖ ∧ ψ w = z := by
  obtain ⟨R, Ψ, hrR, -, hsm, -, -, hcov⟩ := RUBIN55.exists_extension ψ hr hd ht
  have hK : IsCompact {w : ℂ | ‖w‖ ≤ R} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) R
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    fun w hw => (hsm w hw).continuousAt.continuousWithinAt
  refine ⟨C, fun z hz => ?_⟩
  rcases hcov z with ⟨u, hu, rfl⟩ | ⟨u, hu, h⟩
  · exact absurd (hC u hu.le) (not_le.2 hz)
  · exact ⟨u, hrR.trans_le hu, h⟩

/-- `ψ w` is large when `w` is. -/
lemma exists_near {ψ : ℂ → ℂ} (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, R ≤ ‖w‖ → ‖ψ w - w‖ ≤ 1 := by
  have h := ht (closedBall_mem_nhds (0 : ℂ) one_pos)
  rw [mem_map, ← isCobounded_def, isCobounded_def, ← comap_norm_atTop] at h
  obtain ⟨s, hs, hsub⟩ := h
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
  refine ⟨max R 1, le_max_right _ _, fun w hw => ?_⟩
  simpa using hsub (hR _ ((le_max_left _ _).trans hw))

namespace Boett
variable {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ)
include h

lemma one_lt_pow {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) : 1 < ‖w ^ d ^ n‖ := by
  rw [norm_pow]; exact one_lt_pow₀ hw (pow_ne_zero _ (by have := h.two; omega))

lemma iterate {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) :
    (fun x => P.eval x)^[n] (ψ w) = ψ (w ^ d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.eq _ (h.one_lt_pow hw n), ← pow_mul, pow_succ]

lemma tendsto_pow {w : ℂ} (hw : 1 < ‖w‖) : Tendsto (fun n : ℕ => ‖w‖ ^ d ^ n) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hw).comp
    (_root_.tendsto_pow_atTop_atTop_of_one_lt (by have := h.two; omega))

theorem compl_filled : (filled P)ᶜ = ψ '' {w | 1 < ‖w‖} := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨C, hC⟩ := exists_cover h.diff h.lim 2 (by norm_num)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C < ‖(fun x => P.eval x)^[n] z‖ := by
      by_contra hcon
      push Not at hcon
      exact hz (mem_filled_iff.2 ⟨C, hcon⟩)
    obtain ⟨w, hw, hwz⟩ := hC _ hn
    have key : ∀ n : ℕ, ∀ z : ℂ, (∃ w : ℂ, 1 < ‖w‖ ∧ ψ w = (fun x => P.eval x)^[n] z) →
        ∃ w : ℂ, 1 < ‖w‖ ∧ ψ w = z := by
      intro n
      induction n with
      | zero => intro z hz; simpa using hz
      | succ n ih =>
        rintro z ⟨w, hw, hwz⟩
        rw [Function.iterate_succ_apply] at hwz
        obtain ⟨v, hv, hvz⟩ := ih (P.eval z) ⟨w, hw, hwz⟩
        exact h.fiber z v hv hvz.symm
    exact key n z ⟨w, by linarith, hwz⟩
  · rintro _ ⟨w, hw, rfl⟩ hbd
    obtain ⟨C, hC⟩ := mem_filled_iff.1 hbd
    obtain ⟨R, -, hR⟩ := exists_near h.lim
    obtain ⟨n, hn⟩ := ((h.tendsto_pow hw).eventually_gt_atTop (max R (C + 1))).exists
    have h1 := hC n
    rw [h.iterate hw] at h1
    have h2 := hR (w ^ d ^ n) (by rw [norm_pow]; exact (le_max_left _ _).trans hn.le)
    have h3 := norm_sub_norm_le (w ^ d ^ n) (ψ (w ^ d ^ n))
    rw [norm_sub_rev, norm_pow] at h3
    linarith [le_max_right R (C + 1)]

lemma isClosed_filled : IsClosed (filled P) := by
  rw [← isOpen_compl_iff, h.compl_filled]
  exact isOpen_image_of_inj (isOpen_ext 1) h.diff h.inj

lemma isBounded_filled : IsBounded (filled P) := by
  obtain ⟨C, hC⟩ := exists_cover h.diff h.lim 2 (by norm_num)
  refine (isBounded_iff_forall_norm_le).2 ⟨C, fun z hz => ?_⟩
  by_contra hcon
  obtain ⟨w, hw, hwz⟩ := hC z (not_le.1 hcon)
  have : z ∈ (filled P)ᶜ := by
    rw [h.compl_filled]; exact ⟨w, show 1 < ‖w‖ by linarith, hwz⟩
  exact this hz

lemma julia_eq : julia P = filled P ∩ closure (ψ '' {w | 1 < ‖w‖}) := by
  rw [julia, frontier_eq_closure_inter_closure, h.isClosed_filled.closure_eq, h.compl_filled]

/-- If `ψ` extends continuously to the circle, the Julia set is the image of the circle. -/
theorem julia_eq_image (hc : ContinuousOn ψ {w | 1 ≤ ‖w‖})
    (heq : ∀ w : ℂ, 1 ≤ ‖w‖ → P.eval (ψ w) = ψ (w ^ d)) : julia P = ψ '' {w | ‖w‖ = 1} := by
  rw [h.julia_eq]
  apply Subset.antisymm
  · rintro z ⟨hzK, hz⟩
    obtain ⟨R, hR1, hR⟩ := exists_near h.lim
    set S : Set ℂ := {w | 1 ≤ ‖w‖} ∩ closedBall 0 (max R (‖z‖ + 2)) with hS
    have hSc : IsCompact S := (isCompact_closedBall _ _).inter_left
      (isClosed_le continuous_const continuous_norm)
    have hcl : IsClosed (ψ '' S) := (hSc.image_of_continuousOn (hc.mono inter_subset_left)).isClosed
    have hz2 : z ∈ closure (ψ '' S) := by
      rw [mem_closure_iff_nhds] at hz ⊢
      intro t ht
      obtain ⟨x, ⟨hxt, hxb⟩, w, hw, rfl⟩ := hz _ (inter_mem ht (ball_mem_nhds z one_pos))
      refine ⟨ψ w, hxt, w, ⟨show 1 ≤ ‖w‖ from le_of_lt hw, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      rcases le_total ‖w‖ R with h1 | h1
      · exact h1.trans (le_max_left _ _)
      · have h2 := hR w h1
        have h3 := norm_sub_norm_le w (ψ w)
        rw [norm_sub_rev] at h3
        rw [mem_ball, dist_eq_norm] at hxb
        have h4 := norm_sub_norm_le (ψ w) z
        exact le_trans (by linarith) (le_max_right _ _)
    rw [hcl.closure_eq] at hz2
    obtain ⟨w, hw, rfl⟩ := hz2
    refine ⟨w, le_antisymm (not_lt.1 fun h1 => ?_) hw.1, rfl⟩
    have : ψ w ∈ (filled P)ᶜ := by rw [h.compl_filled]; exact ⟨w, h1, rfl⟩
    exact this hzK
  · rintro _ ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ = 1 := hw
    constructor
    · have hsph : IsCompact {w : ℂ | ‖w‖ = 1} := by
        convert isCompact_sphere (0 : ℂ) 1 using 1; ext; simp
      have hb := (hsph.image_of_continuousOn (hc.mono fun w hw => (show ‖w‖ = 1 from hw).ge)).isBounded
      refine hb.subset ?_
      rintro _ ⟨n, rfl⟩
      have : ∀ n : ℕ, (fun x => P.eval x)^[n] (ψ w) = ψ (w ^ d ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, heq _ (by rw [norm_pow, hw1, one_pow]), ← pow_mul,
            pow_succ]
      exact ⟨w ^ d ^ n, by simp [hw1], (this n).symm⟩
    · have hmem : w ∈ closure {w : ℂ | 1 < ‖w‖} := by
        have : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] 1) (𝓝 w) := by
          have h1 : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
          have := h1.tendsto 1
          simp only [Complex.ofReal_one, one_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto this ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : (1 : ℝ) < t := ht
        show 1 < ‖(t : ℂ) * w‖
        rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact ht'.trans_le (le_abs_self t)
      exact ((hc w hw1.ge).mono fun v (hv : 1 < ‖v‖) => show 1 ≤ ‖v‖ from hv.le).mem_closure_image hmem

end Boett
end WidomJulia

#print axioms WidomJulia.Boett.julia_eq_image
