import SwitchQ.Upper
import SwitchQ.Lower

/-!
# The three exponents of Shah, Tsitsiklis and Zhong (2011), Section 3, for optimal policies

Each set below collects the exponents that satisfy one of the source's inequalities (2), (3), (4).
The source's exponent is the infimum of the set. All three are shown to be `1`.
-/

open Finset Filter Topology
open scoped ENNReal

namespace SwitchQ

/-- Exponents valid for all sizes and all rates with one constant (inequality (2) of the source). -/
def Exp0 : Set ℝ := {β | ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ lam : E n → ℝ, IsRate lam →
  0 < load lam → load lam < 1 → Qstar lam ≤ ENNReal.ofReal (c * (n : ℝ) ^ β / (1 - load lam))}

/-- The rate matrices of size `n` as their load tends to `1` from below. -/
noncomputable def heavy (n : ℕ) : Filter (E n → ℝ) := comap load (𝓝[<] 1) ⊓ 𝓟 {lam | IsRate lam}

/-- Exponents in the heavy traffic limit: `limsup (1 - ρ) Q* ≤ c n ^ β` for every size `n`, the
upper limit being over rate matrices whose load tends to `1`. -/
def Exp1 : Set ℝ := {β | ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
  limsup (fun lam : E n → ℝ => ENNReal.ofReal (1 - load lam) * Qstar lam) (heavy n) ≤
    ENNReal.ofReal (c * (n : ℝ) ^ β)}

/-- Exponents in the large switch limit: for every load `ρ` in `(0,1)` and every choice of rate
matrices `lam n` of load `ρ`, one for each size, `limsup Q* / n ^ β ≤ c / (1 - ρ)`. -/
def Exp2 : Set ℝ := {β | ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ lam : (n : ℕ) → E n → ℝ,
  (∀ n, 1 ≤ n → IsRate (lam n) ∧ load (lam n) = ρ) →
  limsup (fun n : ℕ => Qstar (lam n) / ENNReal.ofReal ((n : ℝ) ^ β)) atTop ≤
    ENNReal.ofReal (c / (1 - ρ))}

lemma log_absorb {β : ℝ} (hβ : 1 < β) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * (1 + Real.log n) ^ 3 ≤ c * (n : ℝ) ^ β := by
  set ε := (β - 1) / 3 with hε
  have h0 : 0 < ε := by rw [hε]; linarith
  refine ⟨(1 + 1 / ε) ^ 3, by positivity, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : Real.log n ≤ (n:ℝ) ^ ε / ε := Real.log_le_rpow_div hn0.le h0
  have h2 : (1:ℝ) ≤ (n:ℝ) ^ ε := Real.one_le_rpow hn1 h0.le
  have h3 : 1 + Real.log n ≤ (1 + 1 / ε) * (n:ℝ) ^ ε := by
    have : (1 + 1 / ε) * (n:ℝ) ^ ε = (n:ℝ) ^ ε + (n:ℝ) ^ ε / ε := by ring
    linarith
  have h4 : 0 ≤ 1 + Real.log n := by have := Real.log_nonneg hn1; linarith
  have h5 : (n:ℝ) * ((n:ℝ) ^ ε) ^ 3 = (n:ℝ) ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn0]; congr 1; rw [hε]; push_cast; ring
  calc (n:ℝ) * (1 + Real.log n) ^ 3 ≤ n * ((1 + 1 / ε) * (n:ℝ) ^ ε) ^ 3 := by gcongr
    _ = (1 + 1 / ε) ^ 3 * (n * ((n:ℝ) ^ ε) ^ 3) := by ring
    _ = _ := by rw [h5]

lemma one_le_of_lower {β c κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ n : ℕ in atTop, κ * (n : ℝ) ≤ c * (n : ℝ) ^ β) : 1 ≤ β := by
  by_contra hβ
  push Not at hβ
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, h2, h3, h4⟩ := (h.and ((h1.eventually_gt_atTop (c / κ)).and (eventually_ge_atTop 1))).exists
  have hn0 : (0:ℝ) < n := by exact_mod_cast h4
  have h5 : (n:ℝ) = (n:ℝ) ^ (1 - β) * (n:ℝ) ^ β := by
    rw [← Real.rpow_add hn0]; simp
  have h6 : 0 < (n:ℝ) ^ β := Real.rpow_pos_of_pos hn0 β
  rw [div_lt_iff₀ hκ] at h3
  have h7 : κ * (n:ℝ) = ((n:ℝ) ^ (1 - β) * κ) * (n:ℝ) ^ β := by nth_rw 1 [h5]; ring
  have h8 := mul_lt_mul_of_pos_right h3 h6
  linarith

lemma exp0_of_gt {β : ℝ} (hβ : 1 < β) : β ∈ Exp0 := by
  obtain ⟨C, hC, h⟩ := upper_bound
  obtain ⟨c, hc, h'⟩ := log_absorb hβ
  refine ⟨C * c, by positivity, fun n hn lam hr h0 h1 => (h n hn lam hr h0 h1).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 0 < 1 - load lam := by linarith
  refine div_le_div_of_nonneg_right ?_ h2.le
  have := mul_le_mul_of_nonneg_left (h' n hn) hC.le
  linarith

lemma exp1_of_exp0 {β : ℝ} (h : β ∈ Exp0) : β ∈ Exp1 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n hn => limsup_le_of_le (by isBoundedDefault) ?_⟩
  have h1 : ∀ᶠ lam in heavy n, load lam ∈ Set.Ioo (0:ℝ) 1 :=
    (tendsto_comap.mono_left inf_le_left).eventually (Ioo_mem_nhdsLT one_pos)
  have h2 : ∀ᶠ lam in heavy n, IsRate lam := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with lam h3 h4
  have h5 : 0 < 1 - load lam := by linarith [h3.2]
  calc _ ≤ ENNReal.ofReal (1 - load lam) * ENNReal.ofReal (c * (n:ℝ) ^ β / (1 - load lam)) := by
        gcongr; exact h n hn lam h4 h3.1 h3.2
    _ = _ := by rw [← ENNReal.ofReal_mul h5.le]; congr 1; field_simp

lemma exp2_of_exp0 {β : ℝ} (h : β ∈ Exp0) : β ∈ Exp2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun ρ h0 h1 lam hl => limsup_le_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨h2, h3⟩ := hl n hn
  have h4 := h n hn (lam n) h2 (by rw [h3]; exact h0) (by rw [h3]; exact h1)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h6 : 0 < (n:ℝ) ^ β := Real.rpow_pos_of_pos hn0 β
  refine ENNReal.div_le_of_le_mul (h4.trans (le_of_eq ?_))
  rw [h3, ← ENNReal.ofReal_mul (div_nonneg hc.le (by linarith))]
  congr 1; ring

lemma one_le_of_exp1 {β : ℝ} (h : β ∈ Exp1) : 1 ≤ β := by
  obtain ⟨c, hc, h⟩ := h
  refine one_le_of_lower (c := c) (κ := 1 / 16) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : Tendsto (unif n) (𝓝[<] (1:ℝ)) (heavy n) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · have : load ∘ unif n = id := funext fun ρ => unif_load (by omega) ρ
      rw [this]; exact tendsto_id
    · filter_upwards [Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1)] with ρ hρ
      exact unif_rate (by omega) hρ.1.le hρ.2.le
  have h2 : ∀ᶠ ρ in 𝓝[<] (1:ℝ), ENNReal.ofReal (1 / 16 * n) ≤
      ENNReal.ofReal (1 - load (unif n ρ)) * Qstar (unif n ρ) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with ρ hρ
    have h5 : 0 < 1 - ρ := by linarith [hρ.2]
    rw [unif_load (by omega)]
    calc _ = ENNReal.ofReal (1 - ρ) * ENNReal.ofReal (n / (16 * (1 - ρ))) := by
          rw [← ENNReal.ofReal_mul h5.le]; congr 1; field_simp
      _ ≤ _ := by gcongr; exact lower_bound hn hρ.1.le hρ.2
  have h3 : ENNReal.ofReal (1 / 16 * n) ≤
      limsup (fun lam : E n → ℝ => ENNReal.ofReal (1 - load lam) * Qstar lam) (heavy n) :=
    le_limsup_of_frequently_le (h1.frequently h2.frequently) (by isBoundedDefault)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h3.trans (h n (by omega)))

lemma one_le_of_exp2 {β : ℝ} (h : β ∈ Exp2) : 1 ≤ β := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := h (1 / 2) (by norm_num) (by norm_num) (fun n => unif n (1 / 2)) fun n hn =>
    ⟨unif_rate hn (by norm_num) (by norm_num), unif_load hn _⟩
  have h2 := eventually_lt_of_limsup_lt (lt_of_le_of_lt h1
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one (c / (1 - 1 / 2)))))
  refine one_le_of_lower (c := c / (1 - 1 / 2) + 1) (κ := 1 / 8) (by norm_num) ?_
  filter_upwards [h2, eventually_ge_atTop 2] with n h3 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h6 : 0 < (n:ℝ) ^ β := Real.rpow_pos_of_pos hn0 β
  have h4 := (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h6).ne' ENNReal.ofReal_ne_top).1 h3.le
  rw [← ENNReal.ofReal_mul (by positivity)] at h4
  have h5 := (lower_bound hn (le_refl (1 / 2 : ℝ)) (by norm_num)).trans h4
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  refine le_trans (le_of_eq ?_) h7
  ring

/-- **Main theorem.** (i) `Q*(n, λ) ≤ C n (1 + ln n)³ / (1 - ρ)` for every size `n ≥ 1` and every
rate matrix of load `ρ` in `(0,1)`, with one absolute constant `C`. (ii) For uniform traffic,
`n ≥ 2` and `1/2 ≤ ρ < 1`, `Q* ≥ n / (16 (1 - ρ))`. (iii) The three exponents of the source, for
optimal policies, are all equal to `1`. -/
theorem switch_queue_scaling :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ lam : E n → ℝ, IsRate lam → 0 < load lam → load lam < 1 →
      Qstar lam ≤ ENNReal.ofReal (C * n * (1 + Real.log n) ^ 3 / (1 - load lam))) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ < 1 →
      ENNReal.ofReal (n / (16 * (1 - ρ))) ≤ Qstar (fun _ : E n => ρ / n)) ∧
    IsGLB Exp0 1 ∧ IsGLB Exp1 1 ∧ IsGLB Exp2 1 := by
  have key : ∀ S : Set ℝ, (∀ β ∈ S, 1 ≤ β) → (∀ β, 1 < β → β ∈ S) → IsGLB S 1 := fun S h1 h2 =>
    ⟨h1, fun b hb => le_of_forall_gt_imp_ge_of_dense fun a ha => hb (h2 a ha)⟩
  exact ⟨upper_bound, fun n hn ρ h0 h1 => lower_bound hn h0 h1,
    key _ (fun β h => one_le_of_exp1 (exp1_of_exp0 h)) fun β h => exp0_of_gt h,
    key _ (fun β h => one_le_of_exp1 h) fun β h => exp1_of_exp0 (exp0_of_gt h),
    key _ (fun β h => one_le_of_exp2 h) fun β h => exp2_of_exp0 (exp0_of_gt h)⟩

/-- The exponents as infima. -/
theorem exponents_eq_one : sInf Exp0 = 1 ∧ sInf Exp1 = 1 ∧ sInf Exp2 = 1 := by
  obtain ⟨_, _, h0, h1, h2⟩ := switch_queue_scaling
  have ne : ∀ {S : Set ℝ}, (∀ β, 1 < β → β ∈ S) → S.Nonempty := fun h => ⟨2, h 2 (by norm_num)⟩
  exact ⟨h0.csInf_eq (ne fun β h => exp0_of_gt h),
    h1.csInf_eq (ne fun β h => exp1_of_exp0 (exp0_of_gt h)),
    h2.csInf_eq (ne fun β h => exp2_of_exp0 (exp0_of_gt h))⟩

/-- Non-vacuity: for every size and load there are rates of that load, and for all rates of load in
`(0,1)` there is a positive recurrent policy with a stationary distribution of finite mean queue. -/
theorem nonvacuous (n : ℕ) (hn : 1 ≤ n) :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ lam : E n → ℝ, IsRate lam ∧ load lam = ρ) ∧
    ∀ lam : E n → ℝ, IsRate lam → 0 < load lam → load lam < 1 →
      ∃ π : Policy n, PosRec lam π ∧ ∃ ν, Stationary lam π ν ∧ meanQ ν < ∞ := by
  refine ⟨fun ρ h0 h1 => ⟨unif n ρ, unif_rate hn h0.le h1.le, unif_load hn ρ⟩, fun lam h h0 h1 => ?_⟩
  obtain ⟨C, _, hC⟩ := upper_bound
  have h2 : Qstar lam < ∞ := lt_of_le_of_lt (hC n hn lam h h0 h1) ENNReal.ofReal_lt_top
  simp only [Qstar, iInf_lt_iff] at h2
  obtain ⟨π, hp, ν, hν, hm⟩ := h2
  exact ⟨π, hp, ν, hν, hm⟩

end SwitchQ

#print axioms SwitchQ.switch_queue_scaling
#print axioms SwitchQ.exponents_eq_one
#print axioms SwitchQ.nonvacuous
