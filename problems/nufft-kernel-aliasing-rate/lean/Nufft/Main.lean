import Nufft.General
import Nufft.Two
import Nufft.Trivial
/-!
# Main theorems

Conjecture 15 of A. H. Barnett, arXiv:2001.09405v2, says that with `N` and `σ > 1` fixed the
supremum of the exponential rates of the aliasing error is `π √(1 - 1/σ)`. It is false for every
`σ > 1`, even when one bound must hold for all `N` and all real frequencies in the band.
-/
open scoped ENNReal

namespace Nufft

/-- The conjectured rate at `σ = 2` is `π · 0.7071…`, below `π · 0.7299`. -/
theorem rate_two_lt : Real.sqrt (1 - 1/2) < 0.7299 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Theorem 1** (`σ = 2`). One bound for all real `N > 0` and all real `w ≥ 1`. -/
theorem theorem1 : ∃ g : ℝ, 0.7299 ≤ g ∧ g ≤ 0.783 ∧ ∀ N : ℝ, 0 < N → ∀ w : ℝ, 1 ≤ w →
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / (2 * N)) ∧ Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      IsProper (realBand N) ψ (2 * N) ∧
      aliasErr (realBand N) ψ (2 * N) ≤ ENNReal.ofReal (440 * Real.exp (-(Real.pi * g * w))) := by
  refine ⟨0.7299, le_rfl, by norm_num, fun N hN w hw => ?_⟩
  obtain ⟨G⟩ := generator_two
  have hV : ∀ t : ℝ, |t| ≤ 1/4 → (0.949:ℝ) ≤ SR t := fun t ht =>
    le_trans (by norm_num) (SR_ge ht (by norm_num))
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := G.exists_kernel (g := 0.7299) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) hV (n := 2 * N) (N := N) (by positivity)
    (by ring) hw
  refine ⟨ψ, h1, h2, h3, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  have hp := Real.pi_lt_d4
  have he : Real.exp (Real.pi * 0.7299 * (1 + 0.785)) ≤ 61 := by
    have h1 : Real.pi * 0.7299 * (1 + 0.785) ≤ 4 + 0.0932 := by nlinarith
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [Real.exp_add]
    have h2 : Real.exp 4 ≤ 2.7182818286^4 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; gcongr; exact Real.exp_one_lt_d9.le
    have h3 : Real.exp 0.0932 ≤ 1 / (1 - 0.0932) := by
      have := Real.one_sub_le_exp_neg (0.0932)
      rw [Real.exp_neg] at this
      rw [one_div]
      exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp this
    calc _ ≤ (2.7182818286^4 : ℝ) * (1 / (1 - 0.0932)) := by gcongr
      _ ≤ _ := by norm_num
  calc _ ≤ 2 * 3.162 / 0.949 * (61:ℝ) := by gcongr
    _ ≤ 440 := by norm_num

/-- **Theorem 2** (every `σ > 1`). One rate and one constant for all real `N > 0`, `w ≥ 1`. -/
theorem theorem2 {σ : ℝ} (hσ : 1 < σ) : ∃ g C : ℝ, Real.sqrt (1 - 1/σ) < g ∧
    ∀ N : ℝ, 0 < N → ∀ w : ℝ, 1 ≤ w →
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / (σ * N)) ∧ Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      IsProper (realBand N) ψ (σ * N) ∧
      aliasErr (realBand N) ψ (σ * N) ≤ ENNReal.ofReal (C * Real.exp (-(Real.pi * g * w))) := by
  have hpi := Real.pi_pos
  have hσ0 : 0 < σ := by linarith
  set b := 1 / (2 * σ) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1/2 := by rw [hb]; gcongr; linarith
  obtain ⟨θ, κ, hθ, hκ, ⟨G⟩⟩ := exists_generator hb0 hb1
  have e : 1 - 2 * b = 1 - 1/σ := by rw [hb]; field_simp
  rw [e] at hκ
  set g := κ / (Real.pi * θ) with hg
  have hg1 : Real.sqrt (1 - 1/σ) < g := by
    rw [hg, lt_div_iff₀ (by positivity)]; linarith
  have hg0 : 0 < g := (Real.sqrt_nonneg _).trans_lt hg1
  set V := (1 - (1.0472 * b)^2 / 4)^3
  have hV : 0 < V := by
    have : (1.0472 * b)^2 ≤ 1 := by
      have : 1.0472 * b ≤ 1 := by linarith
      exact pow_le_one₀ (by positivity) this
    have : 0 < 1 - (1.0472 * b)^2 / 4 := by linarith
    positivity
  refine ⟨g, 2 * 3.162 / V * Real.exp (Real.pi * g * (1 + θ)), hg1, fun N hN w hw => ?_⟩
  exact G.exists_kernel hb0 hb1 hθ hg0 (by rw [hg]; field_simp; rfl) hV
    (fun t ht => SR_ge ht hb1.le) (by positivity) (by rw [hb]; field_simp) hw

lemma intBand_subset (N : ℝ) : intBand N ⊆ realBand N := fun _ hk => hk.1

lemma bandMin_anti {A B : Set ℝ} (h : A ⊆ B) (ψ : ℝ → ℝ) : bandMin B ψ ≤ bandMin A ψ :=
  biInf_mono h

lemma aliasErr_mono {A B : Set ℝ} (h : A ⊆ B) (ψ : ℝ → ℝ) (n : ℝ) :
    aliasErr A ψ n ≤ aliasErr B ψ n :=
  ENNReal.div_le_div (biSup_mono h) (bandMin_anti h ψ)

lemma IsProper.mono {A B : Set ℝ} (h : A ⊆ B) {ψ : ℝ → ℝ} {n : ℝ} (hp : IsProper B ψ n) :
    IsProper A ψ n :=
  ⟨fun k hk => hp.summable k (h hk), hp.bandMin_pos.trans_le (bandMin_anti h ψ)⟩

/-- For each `σ > 1` one rate `c > π √(1 - 1/σ)` is reached for every `N`, both for all real
frequencies in the band and for the integer ones. -/
theorem better_rate {σ : ℝ} (hσ : 1 < σ) : ∃ c : ℝ, Real.pi * Real.sqrt (1 - 1/σ) < c ∧
    ∀ N : ℝ, 0 < N → c ∈ rates (realBand N) N σ ∧ c ∈ rates (intBand N) N σ := by
  obtain ⟨g, C, hg, h⟩ := theorem2 hσ
  refine ⟨Real.pi * g, by gcongr, fun N hN => ⟨⟨C, 1, fun w hw => ?_⟩,
    ⟨C, 1, fun w hw => ?_⟩⟩⟩
  · obtain ⟨ψ, h1, -, -, h4, h5⟩ := h N hN w hw
    exact ⟨ψ, h1, h4, by rwa [neg_mul]⟩
  · obtain ⟨ψ, h1, -, -, h4, h5⟩ := h N hN w hw
    exact ⟨ψ, h1, h4.mono (intBand_subset N),
      (aliasErr_mono (intBand_subset N) ψ _).trans (by rwa [neg_mul])⟩

/-- **Conjecture 15 is false for every `σ > 1` and every `N > 0`** (all real `|k| ≤ N/2`). -/
theorem conjecture15_false {σ N : ℝ} (hσ : 1 < σ) (hN : 0 < N) :
    ¬ IsLUB (rates (realBand N) N σ) (Real.pi * Real.sqrt (1 - 1/σ)) := by
  obtain ⟨c, hc, h⟩ := better_rate hσ
  exact fun hl => absurd (hl.1 (h N hN).1) (not_le.mpr hc)

/-- The same for the integer frequencies `|k| ≤ N/2`. -/
theorem conjecture15_false_int {σ N : ℝ} (hσ : 1 < σ) (hN : 0 < N) :
    ¬ IsLUB (rates (intBand N) N σ) (Real.pi * Real.sqrt (1 - 1/σ)) := by
  obtain ⟨c, hc, h⟩ := better_rate hσ
  exact fun hl => absurd (hl.1 (h N hN).2) (not_le.mpr hc)

end Nufft
