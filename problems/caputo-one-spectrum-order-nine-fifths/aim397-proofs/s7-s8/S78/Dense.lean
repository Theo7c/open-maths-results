import S78.Eval

/-!
# Section 8: `L` has dense range (Lemma 8.1)

`Sec8` from `Sec1Kernels` (Lemma 1.3 and convergence) and `Sec4` (Lemma 4.2).
-/

open MeasureTheory Set Filter Topology

namespace AIM397.S78

open AIM397.Assembly
open AIM397.NonrealZero (alpha c d b N_B)

/-- `∫_0^∞ κ(r)(1+r)^{-(j+1)} dr`. -/
noncomputable def symR (κ : ℝ → ℝ) (j : ℕ) : ℝ := ∫ r in Ioi (0 : ℝ), κ r / (1 + r) ^ (j + 1)

lemma symR_integrable {κ : ℝ → ℝ} (h : IntegrableOn κ (Ioi 0)) (j : ℕ) :
    IntegrableOn (fun r => κ r / (1 + r) ^ (j + 1)) (Ioi 0) := by
  refine Integrable.mono h (h.1.mul (by fun_prop : Measurable fun r : ℝ =>
    ((1 + r) ^ (j + 1))⁻¹).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [norm_div]
  refine div_le_self (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_le_pow₀ (by linarith)

lemma sym_eq (κ : ℝ → ℝ) (j : ℕ) :
    ∫ r in Ioi (0 : ℝ), (κ r : ℂ) * (1 + (r : ℂ)) ^ (-(((j : ℝ) + 1 : ℝ) : ℂ)) = (symR κ j : ℂ) := by
  rw [symR, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e : (-(((j : ℝ) + 1 : ℝ) : ℂ)) = -((j + 1 : ℕ) : ℂ) := by push_cast; ring
  beta_reduce
  rw [e, Complex.cpow_neg, Complex.cpow_natCast]
  push_cast
  rw [div_eq_mul_inv]

lemma dil_pow (κ : ℝ → ℝ) (j : ℕ) (v : ℝ) :
    ∫ r in Ioi (0 : ℝ), (v / (1 + r)) ^ j * (κ r / (1 + r)) = symR κ j * v ^ j := by
  rw [symR, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have : (1 + r) ≠ 0 := by positivity
  beta_reduce
  rw [div_pow, pow_succ]
  field_simp

lemma dil_pow_integrable {κ : ℝ → ℝ} (h : IntegrableOn κ (Ioi 0)) (j : ℕ) (v : ℝ) :
    IntegrableOn (fun r => (v / (1 + r)) ^ j * (κ r / (1 + r))) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((symR_integrable h j).mul_const (v ^ j)) (fun r (hr : 0 < r) => ?_)
    measurableSet_Ioi
  have : (1 + r) ≠ 0 := by positivity
  beta_reduce
  rw [div_pow, pow_succ]
  field_simp

lemma dil_mem {v r : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hr : 0 < r) : v / (1 + r) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hv.1 (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩

lemma TB_congr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TB f v = TB g v := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  beta_reduce
  rw [h (dil_mem hv hr)]

lemma TA_J_congr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TA (J f) v = TA (J g) v := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have := dil_mem hv hr
  simp only [J]
  rw [h ⟨by linarith [this.2], by linarith [this.1]⟩]

lemma TB_pow (j : ℕ) (v : ℝ) : TB (fun t => t ^ j) v = symR b j * v ^ j := dil_pow b j v

lemma TA_J_pow (ha : IntegrableOn a (Ioi 0)) (j : ℕ) (v : ℝ) :
    TA (J (fun t => t ^ j)) v =
      ∑ i ∈ Finset.range (j + 1), ((-1) ^ i * (j.choose i : ℝ) * symR a i) * v ^ i := by
  have e : ∀ r : ℝ, J (fun t => t ^ j) (v / (1 + r)) * (a r / (1 + r)) =
      ∑ i ∈ Finset.range (j + 1), ((-1) ^ i * (j.choose i : ℝ)) *
        ((v / (1 + r)) ^ i * (a r / (1 + r))) := by
    intro r
    simp only [J]
    rw [show 1 - v / (1 + r) = -(v / (1 + r)) + 1 by ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow]; ring
  simp only [TA, e]
  rw [integral_finsetSum _ fun i _ => (dil_pow_integrable ha i v).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, dil_pow]; ring

lemma ev_injective {δ : ℝ} (h : δ < 1 / 2) {x y : X}
    (hxy : ∀ v ∈ Icc (0 : ℝ) 1, ev h v x = ev h v y) : x = y :=
  toFun_injective h fun v hv => by rw [← ev_apply h hv, ← ev_apply h hv, hxy v hv]

lemma mk_eq_of_ev {δ : ℝ} (h : δ < 1 / 2) {T : X →L[ℝ] X} {L : X →L[ℝ] Y T} (hL : RepL δ T L)
    {x s : X} (hs : ∀ v ∈ Icc (0 : ℝ) 1, ev h v (T s) = Lfun (toFun δ x) v) :
    L x = Submodule.Quotient.mk s := by
  refine Yfun_injective h T fun v hv => ?_
  rw [hL x hv, Yfun_mk, ← ev_apply h hv, hs v hv]

theorem sec8 (h1 : Sec1Kernels) (h4 : Sec4) : Sec8 := by
  intro δ T L hδ hT hL
  have h := hδ.2.1
  obtain ⟨⟨ha, hb, -, -⟩, -, -, -, -, h13⟩ := h1
  obtain ⟨-, -, hpow, hdense⟩ := h4 δ hδ
  -- Lemma 1.3 at integers
  have hN : ∀ j : ℕ, 0 < symR a j ∧ symR a j < symR b j := fun j => by
    obtain ⟨-, -, h3, h4⟩ := h13 (j + 1) (by positivity)
    rw [N_A, sym_eq, Complex.ofReal_re] at h3 h4
    rw [N_B, sym_eq, Complex.ofReal_re] at h4
    exact ⟨h3, h4⟩
  -- the monomials
  have hm : ∀ j : ℕ, ∃ x : X, ∀ v ∈ Icc (0 : ℝ) 1, ev h v x = v ^ j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨(1, 0), fun v _ => ?_⟩
      simp [ev]
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      obtain ⟨x, -, hx, -⟩ := hpow (((j : ℝ) + 1 : ℝ) : ℂ) (by
        rw [Complex.ofReal_re]; linarith [hδ.1])
      refine ⟨x, fun v hv => ?_⟩
      rw [ev_apply h hv, hx hv]
      have : ((((j : ℝ) + 1 : ℝ) : ℂ) - 1) = (j : ℂ) := by push_cast; ring
      beta_reduce
      rw [this, Complex.cpow_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  choose m hm using hm
  have hTm : ∀ (j : ℕ), ∀ v ∈ Icc (0 : ℝ) 1, ev h v (T (m j)) = symR b j * v ^ j := by
    intro j v hv
    rw [ev_apply h hv, hT _ hv, ← TB_pow]
    exact TB_congr (fun t ht => by rw [← ev_apply h ht, hm j t ht]) hv
  -- `L` is triangular on monomials
  have hLm : ∀ j : ℕ, L (m j) = Submodule.Quotient.mk (m j +
      ∑ i ∈ Finset.range (j + 1), ((-1) ^ i * (j.choose i : ℝ) * symR a i / symR b i) • m i) := by
    intro j
    refine mk_eq_of_ev h hL fun v hv => ?_
    rw [map_add, map_add, map_sum, map_sum, hTm j v hv, Lfun]
    congr 1
    · rw [← TB_pow]
      exact TB_congr (fun t ht => by rw [← ev_apply h ht, hm j t ht]) hv
    · rw [TA_J_congr (g := fun t => t ^ j)
        (fun t ht => by rw [← ev_apply h ht, hm j t ht]) hv, TA_J_pow ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : symR b i ≠ 0 := ((hN i).1.trans (hN i).2).ne'
      rw [map_smul, map_smul, hTm i v hv, smul_eq_mul]
      field_simp
  have hrange : ∀ j : ℕ, (Submodule.Quotient.mk (m j) : Y T) ∈ L.range := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have e := hLm j
      rw [Finset.sum_range_succ, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
        Submodule.Quotient.mk_smul] at e
      have hs : (Submodule.Quotient.mk (∑ i ∈ Finset.range j,
          ((-1) ^ i * (j.choose i : ℝ) * symR a i / symR b i) • m i) : Y T) ∈ L.range := by
        have : (Submodule.Quotient.mk (∑ i ∈ Finset.range j,
            ((-1) ^ i * (j.choose i : ℝ) * symR a i / symR b i) • m i) : Y T) =
            ∑ i ∈ Finset.range j, ((-1) ^ i * (j.choose i : ℝ) * symR a i / symR b i) •
              (Submodule.Quotient.mk (m i) : Y T) := by
          change T.ker.mkQ _ = _
          rw [map_sum]; rfl
        rw [this]
        exact Submodule.sum_mem _ fun i hi =>
          Submodule.smul_mem _ _ (ih i (Finset.mem_range.1 hi))
      set q : ℝ := (-1) ^ j * (j.choose j : ℝ) * symR a j / symR b j with hq
      have hb0 : 0 < symR b j := (hN j).1.trans (hN j).2
      have hq1 : 1 + q ≠ 0 := by
        have h1 : |q| < 1 := by
          rw [hq, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            Nat.choose_self, Nat.cast_one, abs_one, one_mul, abs_of_pos (hN j).1, abs_of_pos hb0,
            div_lt_one hb0]
          exact (hN j).2
        have := (abs_lt.1 h1).1
        linarith
      have hmem : (1 + q) • (Submodule.Quotient.mk (m j) : Y T) ∈ L.range := by
        have e2 : (1 + q) • (Submodule.Quotient.mk (m j) : Y T) = L (m j) -
            Submodule.Quotient.mk (∑ i ∈ Finset.range j,
              ((-1) ^ i * (j.choose i : ℝ) * symR a i / symR b i) • m i) := by
          rw [e, add_smul, one_smul]; abel
        rw [e2]
        exact Submodule.sub_mem _ ⟨m j, rfl⟩ hs
      have := Submodule.smul_mem _ (1 + q)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hq1, one_smul] at this
  -- density
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨Q, z, hz, hxz⟩ := hdense x ε hε
  have ez : z = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • m i := by
    refine ev_injective h fun v hv => ?_
    rw [ev_apply h hv, hz hv, map_sum]
    beta_reduce
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hm i v hv, smul_eq_mul]
  have hzr : (Submodule.Quotient.mk z : Y T) ∈ L.range := by
    have : (Submodule.Quotient.mk z : Y T) = ∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i • (Submodule.Quotient.mk (m i) : Y T) := by
      rw [ez]
      change T.ker.mkQ _ = _
      rw [map_sum]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrange i)
  refine ⟨Submodule.Quotient.mk z, hzr, ?_⟩
  rw [dist_eq_norm, ← Submodule.Quotient.mk_sub]
  exact (Submodule.Quotient.norm_mk_le _ _).trans_lt hxz

end AIM397.S78
