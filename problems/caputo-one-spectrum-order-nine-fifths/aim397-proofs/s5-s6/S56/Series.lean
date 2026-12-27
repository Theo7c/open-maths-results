import S56.EMulti
import S56.Semigroup
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Corollary 6.5: the series `Φ` converges and is `C¹`, given Lemma 6.2
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b)

lemma beta_pos : 0 < beta := by unfold beta; norm_num

/-- The conclusion of Lemma 6.2: `I^β = T_B ∘ R` with `R` bounded on `X`. -/
def HasR (δ : ℝ) (T R : X →L[ℝ] X) : Prop :=
  ∀ x : X, EqOn (toFun δ (T (R x))) (RL beta (toFun δ x)) (Icc 0 1)

/-- Powers of `I^β`. -/
lemma HasR.pow {δ : ℝ} (h1 : δ < 1 / 2) {T R : X →L[ℝ] X} (h : HasR δ T R) (m : ℕ) (x : X) :
    EqOn (toFun δ (T (R (((T.comp R) ^ m) x)))) (RL ((m + 1) * beta) (toFun δ x)) (Icc 0 1) := by
  induction m with
  | zero => intro v hv; simpa using h x hv
  | succ m ih =>
    intro v hv
    have e : ((T.comp R) ^ (m + 1)) x = T (R (((T.comp R) ^ m) x)) := by
      rw [pow_succ']; rfl
    have hl : (0 : ℝ) < (m + 1) * beta := mul_pos (by positivity) beta_pos
    rw [e, h _ hv, RL_congr (g := RL ((m + 1) * beta) (toFun δ x))
      (fun s hs => ih ⟨hs.1.le, hs.2.le.trans hv.2⟩),
      RL_RL' beta_pos hl (toFun_continuousOn h1 x) hv]
    congr 1; push_cast; ring

lemma pow_bound (n : ℕ) : ((n : ℝ) + 1) ^ 3 ≤ 8 ^ n := by
  have h : n + 1 ≤ 2 ^ n := n.lt_two_pow_self
  have h2 : ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast h
  calc _ ≤ ((2 : ℝ) ^ n) ^ 3 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma CE_le {δ : ℝ} (h1 : δ < 1 / 2) (n : ℕ) :
    CE h1 n ≤ 8 * alpha / c * AA * (16 * AA * KX h1) ^ n := by
  have hc := c_pos
  have ha := alpha_pos
  have hA := AA_one
  have hK := KX_one h1
  unfold CE
  calc _ = 8 * alpha / c * AA * (2 ^ n * ((n : ℝ) + 1) ^ 3 * AA ^ n * KX h1 ^ n) := by
        rw [pow_succ, pow_succ]; ring
    _ ≤ 8 * alpha / c * AA * (2 ^ n * 8 ^ n * AA ^ n * KX h1 ^ n) := by
        gcongr; exact pow_bound n
    _ = _ := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num

/-- **Corollary 6.5**, given Lemma 6.2 in the form `HasR`. -/
theorem Ker.series (hk : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) {T R : X →L[ℝ] X}
    (hR : HasR δ T R) {L : X →L[ℝ] Y T} (hL : RepL δ T L) :
    ∃ (r₀ : ℝ) (Φ : X → Y T), 0 < r₀ ∧
      (∀ x : X, ‖x‖ < r₀ →
        (∃ B : ℕ → ℝ, Summable B ∧
          ∀ m : ℕ, ∀ v ∈ Ioo (0 : ℝ) 1, |PhiTerm (toFun δ x) m v| ≤ B m) ∧
        ∀ v ∈ Ioo (0 : ℝ) 1,
          Summable (fun m => |PhiTerm (toFun δ x) m v|) ∧
            Yfun δ T (Φ x) v = PhiFun (toFun δ x) v) ∧
      ContDiffOn ℝ 1 Φ (Metric.ball 0 r₀) ∧ Φ 0 = 0 ∧ HasFDerivAt Φ L 0 := by
  have hc := c_pos
  have ha := alpha_pos
  have hA := AA_one
  have hK := KX_one h1
  choose EX hEX hEX' using fun n => hk.exists_EX h0 h1 n
  let I : X →L[ℝ] X := T.comp R
  let G : ℕ → X →L[ℝ] Y T := fun m => T.ker.mkQL.comp (R.comp (I ^ m))
  let ps : FormalMultilinearSeries ℝ X (Y T) := fun n => match n with
    | 0 => 0
    | 1 => (continuousMultilinearCurryFin1 ℝ X (Y T)).symm L
    | m + 2 => (G m).compContinuousMultilinearMap (EX (m + 2))
  -- constants
  set J : ℝ := 1 + ‖I‖ with hJ
  have hJ1 : 1 ≤ J := le_add_of_nonneg_right (norm_nonneg _)
  set Q : ℝ := ‖T.ker.mkQL‖ * ‖R‖ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set D : ℝ := 8 * alpha / c * AA with hD
  have hD0 : 0 ≤ D := by positivity
  set ρ : ℝ := 16 * AA * KX h1 * J with hρ
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ 16 * AA := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hK) hJ1
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hIm : ∀ m, ‖I ^ m‖ ≤ J ^ (m + 2) := by
    intro m
    calc _ ≤ ‖I‖ ^ m := by
          rcases m with _ | m
          · simpa using ContinuousLinearMap.norm_id_le
          · exact norm_pow_le' _ (Nat.succ_pos m)
      _ ≤ J ^ m := by gcongr; rw [hJ]; linarith
      _ ≤ _ := pow_le_pow_right₀ hJ1 (by omega)
  have hE : ∀ n, ‖EX n‖ ≤ D * (16 * AA * KX h1) ^ n := fun n => (hEX n).trans (CE_le h1 n)
  have hG : ∀ m, ‖ps (m + 2)‖ ≤ Q * D * ρ ^ (m + 2) := by
    intro m
    calc _ ≤ ‖G m‖ * ‖EX (m + 2)‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ (‖T.ker.mkQL‖ * (‖R‖ * J ^ (m + 2))) * (D * (16 * AA * KX h1) ^ (m + 2)) := by
          refine mul_le_mul ?_ (hE _) (norm_nonneg _) (by positivity)
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact hIm m
      _ = _ := by rw [hρ, hQ, mul_pow _ J]; ring
  have hps : ∀ n, ‖ps n‖ ≤ (‖L‖ + Q * D) * ρ ^ n := by
    intro n
    match n with
    | 0 =>
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      change ‖(0 : Y T)‖ ≤ _
      rw [norm_zero]; positivity
    | 1 =>
      simp only [ps, LinearIsometryEquiv.norm_map, pow_one]
      calc ‖L‖ ≤ (‖L‖ + Q * D) * 1 := by linarith [mul_nonneg hQ0 hD0]
        _ ≤ _ := by gcongr
    | m + 2 =>
      refine (hG m).trans ?_
      gcongr
      linarith [norm_nonneg L]
  let r1 : NNReal := ⟨ρ⁻¹, by positivity⟩
  have hrad : (r1 : ENNReal) ≤ ps.radius := by
    refine ps.le_radius_of_bound (‖L‖ + Q * D) fun n => ?_
    calc _ ≤ (‖L‖ + Q * D) * ρ ^ n * (ρ⁻¹) ^ n := by
          gcongr
          · exact hps n
          · exact le_rfl
      _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow, mul_one]
  have hr1 : 0 < (r1 : ENNReal) := by
    rw [ENNReal.coe_pos]; exact inv_pos.2 hρ0
  have hps0 : 0 < ps.radius := hr1.trans_le hrad
  have hball := ps.hasFPowerSeriesOnBall hps0
  have hsub : ∀ x : X, ‖x‖ < ρ⁻¹ → x ∈ Metric.eball (0 : X) ps.radius := by
    intro x hx
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    exact hx
  -- the terms as functions
  have hterm : ∀ (x : X) (m : ℕ), ∀ v ∈ Icc (0 : ℝ) 1,
      Yfun δ T (ps (m + 2) fun _ => x) v = PhiTerm (toFun δ x) m v := by
    intro x m v hv
    have e1 : Yfun δ T (ps (m + 2) fun _ => x) v =
        toFun δ (T (R ((I ^ m) (EX (m + 2) fun _ => x)))) v := rfl
    rw [e1, hR.pow h1 m _ hv, PhiTerm]
    exact RL_congr fun s hs => hEX' (m + 2) x ⟨hs.1.le, hs.2.le.trans hv.2⟩
  let ev : ℝ → Y T →L[ℝ] ℝ := fun v => (evL h1 v).comp (T.ker.liftQL T le_rfl)
  have hev : ∀ (y : Y T), ∀ v ∈ Icc (0 : ℝ) 1, ev v y = Yfun δ T y v := by
    intro y v hv
    simp only [ev, ContinuousLinearMap.comp_apply]
    rw [evL_apply h1 hv]; rfl
  have hevn : ∀ v, ‖ev v‖ ≤ KX h1 * ‖T.ker.liftQL T le_rfl‖ := fun v =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact norm_evL h1 v)
  refine ⟨ρ⁻¹, ps.sum, inv_pos.2 hρ0, fun x hx => ?_, ?_, ?_, ?_⟩
  · have hB : Summable fun m => KX h1 * ‖T.ker.liftQL T le_rfl‖ *
        (Q * D * ((ρ * ‖x‖) ^ m * (ρ * ‖x‖) ^ 2)) := by
      have hq : ρ * ‖x‖ < 1 := by
        calc _ < ρ * ρ⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ hρ0.ne'
      exact (((summable_geometric_of_lt_one (by positivity) hq).mul_right _).mul_left _).mul_left _
    have hle : ∀ m : ℕ, ∀ v ∈ Ioo (0 : ℝ) 1, |PhiTerm (toFun δ x) m v| ≤
        KX h1 * ‖T.ker.liftQL T le_rfl‖ * (Q * D * ((ρ * ‖x‖) ^ m * (ρ * ‖x‖) ^ 2)) := by
      intro m v hv
      have hv' := Ioo_subset_Icc_self hv
      rw [← hterm x m v hv', ← hev _ v hv']
      refine ((ev v).le_opNorm _).trans ?_
      have h2 : ‖ps (m + 2) fun _ => x‖ ≤ Q * D * ((ρ * ‖x‖) ^ m * (ρ * ‖x‖) ^ 2) := by
        refine ((ps (m + 2)).le_opNorm _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, mul_pow, ← mul_assoc]
        gcongr
        exact hG m
      exact mul_le_mul (hevn v) h2 (norm_nonneg _) (by positivity)
    refine ⟨⟨_, hB, hle⟩, fun v hv => ⟨hB.of_nonneg_of_le (fun _ => abs_nonneg _)
      fun m => hle m v hv, ?_⟩⟩
    have hv' := Ioo_subset_Icc_self hv
    have hs := hball.hasSum (hsub x hx)
    rw [zero_add] at hs
    have hs2 := (ev v).hasSum hs
    have hs3 := (hasSum_nat_add_iff' 2).2 hs2
    have e2 : ∀ m, (ev v) (ps (m + 2) fun _ => x) = PhiTerm (toFun δ x) m v := fun m => by
      rw [hev _ v hv', hterm x m v hv']
    have e3 : ∑ i ∈ Finset.range 2, (ev v) (ps i fun _ => x) = Lfun (toFun δ x) v := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have : (ps 0 fun _ => x) = 0 := rfl
      have h3 : (ps 1 fun _ => x) = L x := rfl
      rw [this, h3, map_zero, zero_add, hev _ v hv', hL x hv']
    have hs4 : HasSum (fun m => PhiTerm (toFun δ x) m v)
        ((ev v) (ps.sum x) - Lfun (toFun δ x) v) := by
      rw [← e3]; simpa only [e2, Function.comp] using hs3
    rw [PhiFun, hs4.tsum_eq, hev _ v hv']; ring
  · exact (hball.analyticOnNhd.contDiffOn_of_completeSpace).mono fun x hx =>
      hsub x (by simpa using hx)
  · have := hball.coeff_zero (fun _ => 0)
    rw [← this]; rfl
  · have := hball.hasFPowerSeriesAt.hasFDerivAt
    have e : (continuousMultilinearCurryFin1 ℝ X (Y T)) (ps 1) = L :=
      (continuousMultilinearCurryFin1 ℝ X (Y T)).apply_symm_apply L
    rwa [e] at this

end AIM397.S56
