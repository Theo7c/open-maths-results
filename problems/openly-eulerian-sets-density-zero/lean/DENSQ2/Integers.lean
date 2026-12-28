import DENSQ2.Master
import DENSQ2.Count

/-! # `D = Z`: Theorem 1 in every dimension, and Theorem 2 -/

namespace DENSQ2
open Set Filter Topology
open scoped ENNReal

noncomputable def zData : LocalData Zp ℤ where
  P p := Ideal.span {(p : ℤ)}
  max p := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
  ne_bot p := by simpa [Ideal.span_singleton_eq_bot] using p.2.ne_zero
  inj p q h := by
    have := Ideal.span_singleton_eq_span_singleton.1 h
    exact Subtype.ext (Int.associated_iff_natAbs.1 this)
  ball p e := (Ideal.span {(p : ℤ_[p]) ^ e}).toAddSubgroup
  ball_open p e := by
    have : ((Ideal.span {(p : ℤ_[p]) ^ e}).toAddSubgroup : Set ℤ_[p]) =
        Metric.closedBall 0 ((p : ℝ) ^ (-e : ℤ)) := by
      ext x
      simp [← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [this]
    refine IsUltrametricDist.isOpen_closedBall _ ?_
    exact (zpow_pos (by exact_mod_cast p.2.pos) _).ne'
  basis p V hV := by
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨e, he⟩ := PadicInt.exists_pow_neg_lt p hr
    refine ⟨e, fun x hx => hrV ?_⟩
    have hx' : x ∈ (Ideal.span {(p : ℤ_[p]) ^ e} : Ideal ℤ_[p]) := hx
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hx'
    simpa using hx'.trans_lt he
  mem_ball p e d := by
    change algebraMap ℤ ℤ_[p] d ∈ (Ideal.span {(p : ℤ_[p]) ^ e} : Ideal ℤ_[p]) ↔ _
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← PadicInt.norm_int_le_pow_iff_dvd]
    simp
  dense p := by simpa using PadicInt.denseRange_intCast (p := p)

/-- Theorem 1(a) for `D = Z`. -/
theorem theorem1aZ (n : ℕ) (hn : 1 ≤ n) : Theorem1a Zp ℤ n := by
  have : NeZero n := ⟨by omega⟩
  exact zData.theorem1a

/-- Points with `max |x_i| < 2^j`. -/
def small (n j : ℕ) : Set (Fin n → ℤ) := {x | ∀ m, |x m| < 2 ^ j}

lemma small_ok {n : ℕ} [NeZero n] (j : ℕ) (c : Fin n → ℤ) (b : Ideal ℤ) (hb : b ≠ ⊥) :
    ¬ coset c b ⊆ small n j := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  intro h
  have h1 := h (show (fun m => c m + a * (|c 0| + 2 ^ j)) ∈ coset c b by
    intro m
    simpa using b.mul_mem_right _ ha) 0
  have h2 : 1 ≤ |a| := Int.one_le_abs ha0
  have h3 : (0:ℤ) < 2 ^ j := by positivity
  have h4 : |a * (|c 0| + 2 ^ j)| = |a| * (|c 0| + 2 ^ j) := by
    rw [abs_mul, abs_of_pos (a := |c 0| + 2 ^ j) (by positivity)]
  have h5 : |a * (|c 0| + 2 ^ j)| ≤ |c 0 + a * (|c 0| + 2 ^ j)| + |c 0| := by
    calc _ = |(c 0 + a * (|c 0| + 2 ^ j)) - c 0| := by ring_nf
      _ ≤ _ := abs_sub _ _
  nlinarith [abs_nonneg (c 0)]

theorem theorem1bZ (n : ℕ) (hn : 1 ≤ n) : Theorem1bZ n := by
  have : NeZero n := ⟨by omega⟩
  intro ε h0 h1
  obtain ⟨X, h2, h3, h4, J, k, hX, hk⟩ := theorem1aZ n hn ε h0 h1 (small n) small_ok
  refine ⟨X, h2, h3, h4, fun B hB => ?_⟩
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ b ∈ B, ∀ m, |b m| ≤ R := by
    obtain ⟨R, hR⟩ := hB.exists_norm_le
    exact ⟨max R 1, le_max_right _ _, fun b hb m =>
      ((norm_le_pi_norm b m).trans (hR b hb)).trans (le_max_left _ _)⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR1
  let C : ℝ := 1 + Real.log R / Real.log 2 + 1 / Real.log 2
  have hC : ∀ r : ℚ, 1 ≤ |r| → (inBox X B r).Finite ∧
      ((inBox X B r).ncard : ℝ) ≤ C * (1 + Real.log |(r : ℝ)|) := by
    intro r hr
    have hr' : (1:ℝ) ≤ |(r:ℝ)| := by exact_mod_cast hr
    have hy : 1 ≤ |(r:ℝ)| * R := by nlinarith
    have hs := sparse_count k (inBox X B r) hy (by
      rintro x ⟨hx, b, hb, hxb⟩
      rw [hX] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨j, rfl, ?_⟩
      have := hk j hj
      simp only [small, mem_ofPred_eq, not_forall, not_lt] at this
      obtain ⟨m, hm⟩ := this
      have hm' : (2:ℝ) ^ j ≤ |(k j m : ℝ)| := by exact_mod_cast hm
      rw [hxb m, abs_mul] at hm'
      exact hm'.trans (by gcongr; exact hR b hb m))
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [Real.log_mul (by positivity) (by positivity)]
    have hlr : 0 ≤ Real.log |(r:ℝ)| := Real.log_nonneg hr'
    have e1 : 0 ≤ Real.log R / Real.log 2 := by positivity
    have e2 : 0 ≤ 1 / Real.log 2 := by positivity
    have e3 : (Real.log |(r:ℝ)| + Real.log R) / Real.log 2 =
      Real.log |(r:ℝ)| * (1 / Real.log 2) + Real.log R / Real.log 2 := by ring
    rw [e3]
    simp only [C]
    nlinarith [mul_nonneg e1 hlr]
  refine ⟨⟨C, hC⟩, ?_⟩
  rintro ⟨c, hc0, hc⟩
  have hrinf : Tendsto (fun r : ℚ => |(r:ℝ)|) rInf atTop := by
    have h : Tendsto (fun r : ℚ => |r|) rInf atTop := tendsto_comap
    have := (tendsto_ratCast_atTop_iff (R := ℝ)).2 h
    simpa using this
  have hnum : Tendsto (fun r : ℚ => ((inBox X B r).ncard : ℝ) / |(r:ℝ)| ^ n) rInf (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_
      ((log_ratio C).comp hrinf)
    filter_upwards [hrinf.eventually_ge_atTop 1] with r hr
    have hb := (hC r (by exact_mod_cast hr)).2
    simp only [Function.comp]
    have hp : |(r:ℝ)| ≤ |(r:ℝ)| ^ n := le_self_pow₀ hr (by omega)
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith) hp).trans (by gcongr)
  have h := hnum.div hc hc0.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hrinf.eventually_ge_atTop 1] with r hr
  have : |(r:ℝ)| ^ n ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

theorem theorem2 : Theorem2 := by
  intro A ε h0 h1
  obtain ⟨X, h2, h3, h4, ⟨k, hk⟩, q, hq⟩ := zData.master (n := 1) h0 h1 (small 1) small_ok (one A)
    (fun j z p e => 2 * |z 0| ≤ (p:ℤ) ^ e ∧ (2:ℝ) ^ (j+2) / ε ≤ ((p:ℤ) ^ e : ℤ))
    (by
      intro j z p
      have hp : (1:ℤ) < (p:ℤ) := by exact_mod_cast p.2.one_lt
      have hp' : (1:ℝ) < ((p:ℤ):ℝ) := by exact_mod_cast hp
      have a1 := (tendsto_pow_atTop_atTop_of_one_lt hp).eventually_ge_atTop (2 * |z 0|)
      have a2 := (tendsto_pow_atTop_atTop_of_one_lt hp').eventually_ge_atTop ((2:ℝ) ^ (j+2) / ε)
      filter_upwards [a1, a2] with e b1 b2
      exact ⟨b1, by push_cast; exact_mod_cast b2⟩)
  have hone : one {t : ℤ | (fun _ => t) ∈ X} = X := by
    ext x
    have : (fun _ => x 0) = x := by ext m; rw [Subsingleton.elim m 0]
    simp only [one, mem_ofPred_eq, this]
  refine ⟨{t : ℤ | (fun _ => t) ∈ X}, by rwa [hone], by rwa [hone], by rwa [hone], ?_⟩
  set X' : Set ℤ := {t : ℤ | (fun _ => t) ∈ X} with hX'
  have key : ∀ T : ℕ, 1 ≤ T → (((symmDiff X' A) ∩ Icc (-(T:ℤ)) T).ncard : ℝ) ≤
      1 + Real.log T / Real.log 2 + 2 * T * ε := by
    intro T hT
    have p1 := sparse_count (fun j => k j 0) ((X' \ A) ∩ Icc (-(T:ℤ)) T) (y := T)
      (by exact_mod_cast hT) (by
        rintro x ⟨⟨hx, hxA⟩, hxT⟩
        rcases hk _ hx with h | ⟨j, hj, hjE⟩
        · exact absurd h hxA
        · have hxj : x = k j 0 := congrFun hj 0
          refine ⟨j, hxj, ?_⟩
          simp only [small, mem_ofPred_eq, not_forall, not_lt] at hjE
          obtain ⟨m, hm⟩ := hjE
          rw [Subsingleton.elim m 0, ← hxj] at hm
          have : (2:ℤ) ^ j ≤ T := hm.trans (abs_le.2 hxT)
          exact_mod_cast this)
    have p2 := rest_union h0 h1 (fun j => (q j).1 0) (fun j => ((q j).2.1 : ℤ) ^ (q j).2.2) T
      ((A \ X') ∩ Icc (-(T:ℤ)) T) (by
        rintro x ⟨⟨hxA, hx⟩, hxT⟩
        obtain ⟨j, hj1, ⟨hj2, hj3⟩, hj4⟩ := hq _ hx
        refine ⟨j, pow_pos (by exact_mod_cast (q j).2.1.2.pos) _, hj2, hj3, ?_, ?_, abs_le.2 hxT⟩
        · rintro rfl; exact hj1 hxA
        · have := hj4 0
          simpa [zData, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using this)
    have hu : (symmDiff X' A) ∩ Icc (-(T:ℤ)) T =
        ((X' \ A) ∩ Icc (-(T:ℤ)) T) ∪ ((A \ X') ∩ Icc (-(T:ℤ)) T) := by
      rw [← union_inter_distrib_right]; rfl
    rw [hu]
    have : ((((X' \ A) ∩ Icc (-(T:ℤ)) T) ∪ ((A \ X') ∩ Icc (-(T:ℤ)) T)).ncard : ℝ) ≤ _ :=
      Nat.cast_le.2 (ncard_union_le _ _)
    push_cast at this
    linarith [p1.2, p2.2]
  have hlim : Tendsto (fun T : ℕ => (1 + 1 / Real.log 2) * (1 + Real.log T) / T + ε) atTop
      (𝓝 ε) := by
    simpa using ((log_ratio (1 + 1 / Real.log 2)).comp tendsto_natCast_atTop_atTop).add_const ε
  rw [upperDensity, ← hlim.limsup_eq]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
    have hlT : 0 ≤ Real.log T := Real.log_nonneg hT'
    have e2 : 0 ≤ 1 / Real.log 2 := by positivity
    have e3 : Real.log T / Real.log 2 = 1 / Real.log 2 * Real.log T := by ring
    have hb : 1 + Real.log T / Real.log 2 ≤ (1 + 1 / Real.log 2) * (1 + Real.log T) := by
      rw [e3]; nlinarith
    calc _ ≤ (1 + Real.log T / Real.log 2 + 2 * T * ε) / (2 * T + 1) := by
          gcongr; exact key T hT
      _ = (1 + Real.log T / Real.log 2) / (2 * T + 1) + 2 * T * ε / (2 * T + 1) := by rw [add_div]
      _ ≤ _ := by
        gcongr ?_ + ?_
        · exact div_le_div₀ (by positivity) hb (by positivity) (by linarith)
        · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact (isBoundedUnder_of ⟨0, fun T => by positivity⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

end DENSQ2
