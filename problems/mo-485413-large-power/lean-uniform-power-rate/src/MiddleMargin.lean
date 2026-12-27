/-
**(M6)** No failure of `tr A^s ≥ ‖A^s‖_F²` for `S₀ ≤ s ≤ c_* d²/(log d)²`, on one event of
probability `1 - O(d⁻²)`; section 3 (margin) of the note.  With (M5): the whole range
`2 ≤ s ≤ c_* d²/(log d)²`.
-/
import Mathlib
import FixedPowers
import GaussianE3

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Lower bound for one term of the band. -/
noncomputable def mz (η : ℝ) : ℝ := Real.exp (-4) * (1 - Real.exp (-η))

lemma mz_pos {η : ℝ} (h : 0 < η) : 0 < mz η := by
  have : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact mul_pos (Real.exp_pos _) (by linarith)

lemma band_term {g η : ℝ} {s : ℕ} (hs : 4 ≤ s) (hη : 0 < η) (h1 : η / s ≤ g) (h2 : g ≤ 1 / s) :
    mz η ≤ ((1 - g) / (1 + g)) ^ s - ((1 - g) / (1 + g)) ^ (2 * s) := by
  have hs0 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hsp : (0 : ℝ) < s := by linarith
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) h1
  have hg4 : g ≤ 1 / 4 := h2.trans (one_div_le_one_div_of_le (by norm_num) hs0)
  set a := (1 - g) / (1 + g) with ha
  have h1g : 0 < 1 + g := by linarith
  have a1 : 1 - 2 * g ≤ a := by rw [ha, le_div_iff₀ h1g]; nlinarith
  have a2 : a ≤ 1 - g := by rw [ha, div_le_iff₀ h1g]; nlinarith
  have a0 : 0 ≤ a := by linarith
  have b1 : Real.exp (-(4 * g)) ≤ a := by
    refine le_trans ?_ a1
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp (4 * g)
    calc (1 : ℝ) ≤ (1 - 2 * g) * (4 * g + 1) := by nlinarith
      _ ≤ _ := by gcongr; linarith
  have b2 : a ≤ Real.exp (-g) := a2.trans (by linarith [Real.add_one_le_exp (-g)])
  have c1 : Real.exp (-4) ≤ a ^ s := by
    calc Real.exp (-4) ≤ Real.exp (-(4 * g)) ^ s := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have : s * g ≤ 1 := by rwa [le_div_iff₀' hsp] at h2
          linarith
      _ ≤ _ := by gcongr
  have c2 : a ^ s ≤ Real.exp (-η) := by
    calc a ^ s ≤ Real.exp (-g) ^ s := by gcongr
      _ = Real.exp (s * -g) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          rw [div_le_iff₀' hsp] at h1
          linarith
  have hη1 : 0 ≤ 1 - Real.exp (-η) := by
    have : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  rw [mul_comm 2 s, pow_mul, show a ^ s - (a ^ s) ^ 2 = a ^ s * (1 - a ^ s) by ring, mz]
  exact mul_le_mul c1 (by linarith) hη1 (by positivity)

lemma any_term {g : ℝ} (h0 : 0 ≤ g) (h5 : g ≤ 5) (s : ℕ) :
    -(2 * (2 / 3 : ℝ) ^ s) ≤ ((1 - g) / (1 + g)) ^ s - ((1 - g) / (1 + g)) ^ (2 * s) := by
  have h1g : 0 < 1 + g := by linarith
  set a := (1 - g) / (1 + g) with ha
  have hp : (0 : ℝ) ≤ (2 / 3) ^ s := by positivity
  rw [mul_comm 2 s, pow_mul]
  rcases le_total g 1 with h | h
  · have a0 : 0 ≤ a := div_nonneg (by linarith) h1g.le
    have a1 : a ≤ 1 := by rw [ha, div_le_one h1g]; linarith
    have b0 : 0 ≤ a ^ s := by positivity
    have b1 : a ^ s ≤ 1 := pow_le_one₀ a0 a1
    nlinarith
  · have a0 : |a| ≤ 2 / 3 := by
      rw [ha, abs_div, abs_of_pos h1g, abs_of_nonpos (by linarith), div_le_iff₀ h1g]; linarith
    have b : |a ^ s| ≤ (2 / 3) ^ s := by rw [abs_pow]; gcongr
    have b1 : (2 / 3 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have b2 := abs_le.1 b
    have b3 : (a ^ s) ^ 2 ≤ (2 / 3 : ℝ) ^ s := by
      rw [← sq_abs]
      calc _ ≤ ((2 / 3 : ℝ) ^ s) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith
    linarith

/-- The margin of the symmetric model from a band of eigenvalues. -/
lemma margin_lower {g : Fin d → ℝ} (h0 : ∀ k, 0 ≤ g k) (h5 : ∀ k, g k ≤ 5) {s : ℕ} (hs : 4 ≤ s)
    {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ : J ≤ d)
    (hb : ∀ k : Fin d, (J : ℝ) / 2 ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ J → η / s ≤ g k ∧ g k ≤ 1 / s) :
    mz η * (J / 2) - 2 * d * (2 / 3 : ℝ) ^ s
      ≤ ∑ k, (((1 - g k) / (1 + g k)) ^ s - ((1 - g k) / (1 + g k)) ^ (2 * s)) := by
  classical
  set I : Finset (Fin d) := Finset.univ.filter fun k => J / 2 ≤ (k : ℕ) ∧ (k : ℕ) < J with hI
  have hm := mz_pos hη
  have hcard : (J : ℝ) / 2 ≤ I.card := by
    have h1 : Finset.Ico (J / 2) J ⊆ I.image Fin.val := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_image.2 ⟨⟨i, by omega⟩, by simp [hI, hi.1, hi.2], rfl⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Nat.card_Ico] at h2
    have h3 : J ≤ 2 * I.card := by omega
    have h4 : (J : ℝ) ≤ 2 * I.card := by exact_mod_cast h3
    linarith
  have hterm : ∀ k, (if k ∈ I then mz η else 0) - 2 * (2 / 3 : ℝ) ^ s
      ≤ ((1 - g k) / (1 + g k)) ^ s - ((1 - g k) / (1 + g k)) ^ (2 * s) := by
    intro k
    split_ifs with hk
    · rw [hI, Finset.mem_filter] at hk
      obtain ⟨-, k1, k2⟩ := hk
      have k3 : (J : ℝ) / 2 ≤ (k : ℝ) + 1 := by
        have : J ≤ 2 * ((k : ℕ) + 1) := by omega
        have : (J : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast this
        linarith
      obtain ⟨b1, b2⟩ := hb k k3 (by exact_mod_cast k2)
      have := band_term hs hη b1 b2
      have : (0 : ℝ) ≤ (2 / 3) ^ s := by positivity
      linarith
    · have := any_term (h0 k) (h5 k) s
      linarith
  calc _ ≤ mz η * I.card - 2 * d * (2 / 3 : ℝ) ^ s := by gcongr
    _ = ∑ k : Fin d, ((if k ∈ I then mz η else 0) - 2 * (2 / 3 : ℝ) ^ s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => hterm k

lemma gEig_le_norm (B : Mat) (k : Fin d) : gEig B k ≤ ‖gram B‖ := by
  set hG := isHermitian_gram B
  set i : Fin d := (Fintype.equivOfCardEq (Fintype.card_fin _))
    (Fin.cast (Fintype.card_fin d).symm k.rev) with hi
  have h0 : gEig B k = hG.eigenvalues i := by simp [gEig, IsHermitian.eigenvalues, hi]
  have h1 : (hG.eigenvectorBasis i).ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp = 1 := by
    have := hG.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [dotProduct, sq] using this
  have h2 : qf (gram B) (hG.eigenvectorBasis i).ofLp = hG.eigenvalues i := by
    rw [qf, hG.mulVec_eigenvectorBasis, dotProduct_smul, h1]; simp
  rw [h0, ← h2]
  exact (le_abs_self _).trans (abs_qf_le _ h1)

/-- The event used in the middle range: (E1), both halves of (E2), and (E3). -/
def EventMid (X : Mat) : Prop :=
  EventE1 41 X ∧ EventE2 (8 * Real.log d) (1 / 12000) X ∧
    (∀ k : Fin d, 8 * Real.log d ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
      gEig ((1 / √d : ℝ) • X) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) ∧
    EventE3 ((1 / √d : ℝ) • X) KE3

/-- `η` of the band `η/s ≤ g_j ≤ 1/s`. -/
noncomputable def etaM : ℝ := 1 / (192000 * CAbs)

/-- The absolute margin, in units of `d/√s`. -/
noncomputable def mu : ℝ := mz etaM / (4 * √CAbs)

lemma etaM_pos : 0 < etaM := by have := CAbs_pos; unfold etaM; positivity
lemma mu_pos : 0 < mu := by
  have := CAbs_pos; have := mz_pos etaM_pos; unfold mu; positivity

/-- **The margin of the symmetric model is at least `μ d/√s - 2d(2/3)^s`.** -/
lemma band_margin {X : Mat} (hX : EventMid X) (hd : 0 < d) (hL : 1 ≤ Real.log d) {s : ℕ}
    (hs : 4 ≤ s) (hs1 : 1 ≤ √cAbs / 40 * √(CAbs * s))
    (hs2 : 32 * Real.log d * √(CAbs * s) ≤ d) :
    mu * (d / √s) - 2 * d * (2 / 3 : ℝ) ^ s
      ≤ ∑ k, (((1 - gEig ((1 / √d : ℝ) • X) k) / (1 + gEig ((1 / √d : ℝ) • X) k)) ^ s
          - ((1 - gEig ((1 / √d : ℝ) • X) k) / (1 + gEig ((1 / √d : ℝ) • X) k)) ^ (2 * s)) := by
  obtain ⟨h1, h2, h3, -⟩ := hX
  have hC := CAbs_pos
  have hc := cAbs_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsp : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set q := √(CAbs * s) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = CAbs * s := Real.sq_sqrt (by positivity)
  set r := d / q with hr
  have hr0 : 0 < r := by positivity
  have hr32 : 32 * Real.log d ≤ r := by rw [hr, le_div_iff₀ hq0]; exact hs2
  set J := ⌊r⌋₊ with hJ
  have hJ1 : (J : ℝ) ≤ r := Nat.floor_le hr0.le
  have hJ2 : r / 2 ≤ J := by have := Nat.lt_floor_add_one r; linarith
  have hrκ : r ≤ √cAbs / 40 * d := by
    rw [hr, div_le_iff₀ hq0]
    calc (d : ℝ) = 1 * d := (one_mul _).symm
      _ ≤ √cAbs / 40 * q * d := by gcongr
      _ = _ := by ring
  have hκ : √cAbs / 40 ≤ 1 := by
    have := Real.sqrt_le_one.2 cAbs_le_one
    linarith
  have hJd : J ≤ d := by
    have : (J : ℝ) ≤ d := hJ1.trans (hrκ.trans (mul_le_of_le_one_left hd0.le hκ))
    exact_mod_cast this
  have hr2 : r ^ 2 / (d : ℝ) ^ 2 = 1 / (CAbs * s) := by
    rw [hr, div_pow, hq2]; field_simp
  have key := margin_lower (g := gEig ((1 / √d : ℝ) • X)) (gEig_nonneg _)
    (fun k => (gEig_le_norm _ k).trans h1.1) hs etaM_pos hJd (fun k k1 k2 => by
      have kK : 8 * Real.log d ≤ (k : ℝ) + 1 := by linarith
      constructor
      · refine le_trans ?_ (h2 k kK)
        have : r / 4 ≤ (k : ℝ) + 1 := by linarith
        calc etaM / s = 1 / 12000 * (r / 4) ^ 2 / (d : ℝ) ^ 2 := by
              rw [show 1 / 12000 * (r / 4) ^ 2 / (d : ℝ) ^ 2 = 1 / 192000 * (r ^ 2 / (d : ℝ) ^ 2) by
                ring, hr2, etaM]
              field_simp
          _ ≤ _ := by gcongr
      · refine (h3 k kK (by linarith)).trans ?_
        calc _ ≤ CAbs * r ^ 2 / (d : ℝ) ^ 2 := by gcongr; linarith
          _ = 1 / s := by rw [mul_div_assoc, hr2]; field_simp)
  refine le_trans ?_ key
  have e : mu * (d / √s) = mz etaM * (r / 4) := by
    rw [mu, hr, hq, Real.sqrt_mul hC.le]
    have : 0 < √(s : ℝ) := Real.sqrt_pos.2 hsp
    have : 0 < √CAbs := Real.sqrt_pos.2 hC
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left (show r / 4 ≤ J / 2 by linarith) (mz_pos etaM_pos).le
  linarith

/-- Constants of Corollary 4 with `C₀ = 41`, `c₁ = 1/12000`, `K₃ = KE3`. -/
noncomputable def cN : ℝ := 4 + 6 * √2 * (6 + 41) / √(1 / 12000)
noncomputable def cT : ℝ := 2 * √((6 + 41) ^ 3) + 10 * 41 + KE3 * √(1 / √(1 / 12000))

lemma cN_pos : 0 < cN := by unfold cN; positivity

/-- **(M6), deterministic.** -/
theorem middle_det : ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ X : Matrix (Fin d) (Fin d) ℝ, EventMid X → ∀ s : ℕ, S₀ ≤ s →
      (s : ℝ) ≤ c * (d : ℝ) ^ 2 / Real.log d ^ 2 →
      frobSq (projProduct X ^ s) ≤ (projProduct X ^ s).trace := by
  have hC := CAbs_pos
  have hc := cAbs_pos
  have hμ := mu_pos
  have hcN := cN_pos
  have hK3 : 0 ≤ KE3 := KE3_nonneg
  have hcT : 0 ≤ cT := by unfold cT; positivity
  -- choice of `S₀`
  have t1 : Tendsto (fun s : ℕ => 2 * ((s : ℝ) * (2 / 3 : ℝ) ^ s)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).const_mul 2
  have t2 : Tendsto (fun s : ℕ => 6 * cN * (cT * ((s / 2 : ℕ) : ℝ) ^ (-(1 / 8) : ℝ))) atTop
      (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by norm_num : 2 ≠ 0)))
    simpa using (h.const_mul cT).const_mul (6 * cN)
  have t3 : Tendsto (fun s : ℕ => √cAbs / 40 * √(CAbs * s)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hC)).const_mul_atTop
      (by positivity)
  obtain ⟨S₀, hS⟩ := eventually_atTop.1 (((t1.eventually (ge_mem_nhds (show (0 : ℝ) < mu / 2 by
    positivity))).and (t2.eventually (ge_mem_nhds (show (0 : ℝ) < mu / 4 by positivity)))).and
    ((t3.eventually (eventually_ge_atTop 1)).and (eventually_ge_atTop 4)))
  -- choice of `d₀`
  have t4 : Tendsto (fun d : ℕ => 6 * cN * (KE3 * √((8 * Real.log d + Real.log d) / d))) atTop
      (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => Real.log d / d) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun d : ℕ => (8 * Real.log d + Real.log d) / d) atTop (𝓝 0) := by
      have := h.const_mul 9
      rw [mul_zero] at this
      exact this.congr fun d => by ring
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    simpa using (h3.const_mul KE3).const_mul (6 * cN)
  obtain ⟨d₀, hD⟩ := eventually_atTop.1 (((t4.eventually (ge_mem_nhds (show (0 : ℝ) < mu / 4 by
    positivity))).and ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ)))).and (eventually_ge_atTop 1))
  refine ⟨S₀, by have := (hS S₀ le_rfl).2.2; omega, (1 / (32 * (√CAbs + 1))) ^ 2, by positivity, d₀,
    fun d hd X hX s hs hsd => ?_⟩
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hS s hs
  obtain ⟨⟨d1, hL⟩, d3⟩ := hD d hd
  have hL : 1 ≤ Real.log d := hL
  have hd1 : 0 < d := d3
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsp : (4 : ℝ) ≤ s := by exact_mod_cast s4
  have hs0 : (0 : ℝ) < s := by linarith
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs0
  have hrC : 0 < √CAbs := Real.sqrt_pos.2 hC
  have hL0 : 0 < Real.log d := by linarith
  -- `s ≤ s_*` in the form used
  have hsq : √(s : ℝ) ≤ 1 / (32 * (√CAbs + 1)) * (d / Real.log d) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hsd.trans (le_of_eq ?_)⟩
    rw [mul_pow, div_pow]; ring
  have hsq2 : 32 * Real.log d * ((√CAbs + 1) * √s) ≤ d := by
    calc _ ≤ 32 * Real.log d * ((√CAbs + 1) * (1 / (32 * (√CAbs + 1)) * (d / Real.log d))) := by
          gcongr
      _ = d := by field_simp
  have hs2 : 32 * Real.log d * √(CAbs * s) ≤ d := by
    refine le_trans ?_ hsq2
    rw [Real.sqrt_mul hC.le]
    gcongr
    linarith
  have hKd : 8 * Real.log d ≤ d / √s := by
    rw [le_div_iff₀ hrs]
    refine le_trans ?_ hsq2
    have : √(s : ℝ) ≤ (√CAbs + 1) * √s := le_mul_of_one_le_left hrs.le (by linarith)
    calc 8 * Real.log d * √s ≤ 32 * Real.log d * √s := by gcongr; norm_num
      _ ≤ _ := by gcongr
  have hm := band_margin hX hd1 hL s4 s3 hs2
  obtain ⟨e1, e2, -, e3⟩ := hX
  have hcor := paper_corollary4 X (scale_ne_zero hd1) (by positivity : 0 ≤ 8 * Real.log d)
    (by norm_num : (0 : ℝ) < 1 / 12000) hK3 (fun i => (e1.2.2 i).1) e1.1 e1.2.1 e2 e3 s4
  obtain ⟨p1, p2⟩ := hcor
  set u := d / √(s : ℝ) with hu
  have hu0 : 0 < u := by positivity
  set N := 4 * (8 * Real.log d) + 6 * √2 * (6 + 41) / √(1 / 12000) * u with hN
  have hN1 : N ≤ cN * u := by rw [hN, cN, add_mul]; gcongr
  have hN0 : 0 ≤ N := by positivity
  set θ := theta d (8 * Real.log d) (1 / 12000) 41 KE3 (s / 2) with hθ
  have hθ0 : 0 ≤ θ := theta_nonneg (by norm_num) hK3 _
  have hθ1 : 6 * cN * θ ≤ mu / 2 := by
    have e : 6 * cN * θ = 6 * cN * (cT * ((s / 2 : ℕ) : ℝ) ^ (-(1 / 8) : ℝ))
        + 6 * cN * (KE3 * √((8 * Real.log d + Real.log d) / d)) := by
      rw [hθ, theta, cT]; ring
    rw [e]; linarith
  have herr : 6 * θ * N ≤ mu / 2 * u := by
    calc 6 * θ * N ≤ 6 * θ * (cN * u) := by gcongr
      _ = 6 * cN * θ * u := by ring
      _ ≤ _ := by gcongr
  have hexp : 2 * d * (2 / 3 : ℝ) ^ s ≤ mu / 2 * u := by
    have h1 : √(s : ℝ) ≤ s := by
      refine Real.sqrt_le_iff.2 ⟨hs0.le, ?_⟩
      nlinarith
    have h2 : 2 * (√(s : ℝ) * (2 / 3 : ℝ) ^ s) ≤ mu / 2 := by
      refine le_trans ?_ s1
      gcongr
    have h3 : 2 * d * (2 / 3 : ℝ) ^ s = 2 * (√(s : ℝ) * (2 / 3 : ℝ) ^ s) * u := by
      rw [hu]; field_simp
    rw [h3]; gcongr
  rw [Finset.sum_sub_distrib] at hm
  have q1 := (abs_le.1 p1).1
  have q2 := (abs_le.1 p2).2
  linarith

/-- The event of the middle range fails with probability at most `36/d²`. -/
theorem gaussian_eventMid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 88000 ≤ d) :
    P {ω | ¬ EventMid (X ω)} ≤ ENNReal.ofReal (36 / (d : ℝ) ^ 2) := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : P {ω | ¬ EventE1 41 (X ω)} ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) :=
    (gaussian_E1 hX (by omega)).trans (ENNReal.ofReal_le_ofReal (by
      have := num_small hd
      calc _ ≤ 5 * (1 / (d : ℝ) ^ 2) := by gcongr
        _ = _ := by ring))
  have h2 : P {ω | ¬ EventE2 (8 * Real.log d) (1 / 12000) (X ω)}
      ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 2) :=
    (gaussian_E2 hX (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal (by
      gcongr
      · linarith
      · norm_num))
  have h3 := gaussian_E3 hX hd
  have h4 := (gaussian_gk_upper_all hX (8 * Real.log d)).trans
    (ENNReal.ofReal_le_ofReal (show 2 * Real.exp (-(8 * Real.log d)) ≤ 2 / (d : ℝ) ^ 2 by
      have e : Real.exp (-(8 * Real.log d)) = 1 / (d : ℝ) ^ 8 := by
        rw [Real.exp_neg, one_div, show (8 : ℝ) * Real.log d = ((8 : ℕ) : ℝ) * Real.log d by
          norm_num, Real.exp_nat_mul, Real.exp_log hd0]
      rw [e, mul_one_div]
      gcongr
      · linarith
      · norm_num))
  have hsub : {ω | ¬ EventMid (X ω)} ⊆ {ω | ¬ EventE1 41 (X ω)} ∪
      ({ω | ¬ EventE2 (8 * Real.log d) (1 / 12000) (X ω)} ∪
        ({ω | ¬ ∀ k : Fin d, 8 * Real.log d ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
          gEig ((1 / √d : ℝ) • X ω) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2} ∪
        {ω | ¬ EventE3 ((1 / √d : ℝ) • X ω) KE3})) := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    exact hω ⟨not_not.1 hn.1, not_not.1 hn.2.1, not_not.1 hn.2.2.1, not_not.1 hn.2.2.2⟩
  calc _ ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) + (ENNReal.ofReal (1 / (d : ℝ) ^ 2)
        + (ENNReal.ofReal (2 / (d : ℝ) ^ 2) + ENNReal.ofReal (28 / (d : ℝ) ^ 2))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1
          ((measure_union_le _ _).trans (add_le_add h2
            ((measure_union_le _ _).trans (add_le_add h4 h3))))))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **(M6) for Gaussian matrices**: absolute `S₀` and `c_*` such that for all large `d`, outside
probability `36/d²`, there is no failure for any `S₀ ≤ s ≤ c_* d²/(log d)²`. -/
theorem gaussian_middle : ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
      P {ω | ¬ ∀ s : ℕ, S₀ ≤ s → (s : ℝ) ≤ c * (d : ℝ) ^ 2 / Real.log d ^ 2 →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
        ≤ ENNReal.ofReal (36 / (d : ℝ) ^ 2) := by
  obtain ⟨S₀, hS, c, hc, d₀, h⟩ := middle_det
  refine ⟨S₀, hS, c, hc, max d₀ 88000, fun d hd Ω _ P _ X hX => ?_⟩
  exact (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω hE =>
    hω (h d ((le_max_left _ _).trans hd) _ hE))).trans
    (gaussian_eventMid hX ((le_max_right _ _).trans hd))

/-- **(M4)–(M6) together**, the first two ranges of section 8: an absolute `c_*` such that for all
large `d`, outside probability `37/d²`, there is no failure for any `2 ≤ s ≤ c_* d²/(log d)²`.
Nothing is said about larger `s`. -/
theorem gaussian_first_two_ranges : ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
      P {ω | ¬ ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ c * (d : ℝ) ^ 2 / Real.log d ^ 2 →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
        ≤ ENNReal.ofReal (37 / (d : ℝ) ^ 2) := by
  obtain ⟨S₀, -, c, hc, d₀, h⟩ := gaussian_middle
  obtain ⟨c', hc', d₁, h'⟩ := gaussian_small_powers S₀
  have hexp : Tendsto (fun d : ℕ => (S₀ : ℝ) * ((d : ℝ) ^ 2 * Real.exp (-(c' * d)))) atTop
      (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc')
    have h2 := h1.const_mul ((S₀ : ℝ) * (1 / c' ^ 2))
    rw [mul_zero] at h2
    refine h2.congr fun d => ?_
    simp only [Function.comp]
    field_simp
  obtain ⟨d₂, h2⟩ := eventually_atTop.1 (hexp.eventually (ge_mem_nhds (zero_lt_one' ℝ)))
  refine ⟨c, hc, max (max d₀ d₁) (max d₂ 1), fun d hd Ω _ P _ X hX => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h3 : (S₀ : ℝ) * Real.exp (-(c' * d)) ≤ 1 / (d : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq (by ring)) (h2 d (by omega))
  calc _ ≤ P ({ω | ¬ ∀ s : ℕ, 2 ≤ s → s < S₀ →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
        ∪ {ω | ¬ ∀ s : ℕ, S₀ ≤ s → (s : ℝ) ≤ c * (d : ℝ) ^ 2 / Real.log d ^ 2 →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
        refine hω fun s a b => ?_
        rcases Nat.lt_or_ge s S₀ with b' | b'
        · exact hn.1 s a b'
        · exact hn.2 s b' b
    _ ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 2) + ENNReal.ofReal (36 / (d : ℝ) ^ 2) :=
        (measure_union_le _ _).trans (add_le_add ((h' d (by omega) hX).trans
          (ENNReal.ofReal_le_ofReal h3)) (h d (by omega) hX))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end B301

#print axioms B301.middle_det
#print axioms B301.gaussian_middle
#print axioms B301.gaussian_first_two_ranges
