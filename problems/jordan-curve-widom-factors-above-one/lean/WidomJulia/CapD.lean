import WidomJulia.Exterior
import WidomJulia.Rigid

/-! A bounded set mapped into itself by a monic polynomial of degree at least two has capacity at
most one. This is the argument of `RUBIN55.cap_le_one` for a general degree. -/

open Set Filter Topology MeasureTheory Polynomial

namespace WidomJulia

section Polys
variable {P : ℂ[X]} {E : Set ℂ} {B : ℝ}

lemma exists_iterate' (hP : P.Monic) (hd0 : P.natDegree ≠ 0) (hE : ∀ z ∈ E, P.eval z ∈ E) (n : ℕ) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = P.natDegree ^ n ∧ ∀ z ∈ E, q.eval z ∈ E := by
  induction n with
  | zero => exact ⟨X, monic_X, by simp, fun z hz => by simpa using hz⟩
  | succ n ih =>
    obtain ⟨q, hq, hd, he⟩ := ih
    refine ⟨P.comp q, hP.comp hq (by rw [hd]; exact pow_ne_zero _ hd0), ?_, fun z hz => ?_⟩
    · rw [natDegree_comp, hd, pow_succ']
    · rw [eval_comp]; exact hE _ (he z hz)

lemma exists_monic' (hP : P.Monic) (hd : 2 ≤ P.natDegree) (hE : ∀ z ∈ E, P.eval z ∈ E)
    (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (n : ℕ) :
    ∀ k < P.natDegree ^ n, ∃ p : ℂ[X], p.Monic ∧ p.natDegree = k ∧
      ∀ z ∈ E, ‖p.eval z‖ ≤ B ^ (P.natDegree * n) := by
  induction n with
  | zero => intro k hk; exact ⟨1, monic_one, by simp at hk; simp [hk], by simp⟩
  | succ n ih =>
    intro k hk
    have hpos : 0 < P.natDegree ^ n := pow_pos (by omega) n
    obtain ⟨p, hp, hpd, hpb⟩ := ih (k % P.natDegree ^ n) (Nat.mod_lt _ hpos)
    obtain ⟨q, hq, hqd, hqe⟩ := exists_iterate' hP (by omega) hE n
    have ha : k / P.natDegree ^ n < P.natDegree :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    refine ⟨q ^ (k / P.natDegree ^ n) * p, (hq.pow _).mul hp, ?_, fun z hz => ?_⟩
    · rw [(hq.pow _).natDegree_mul hp, hq.natDegree_pow, hqd, hpd, mul_comm]
      exact Nat.div_add_mod k _
    · rw [eval_mul, norm_mul, eval_pow, norm_pow, mul_add, mul_one, pow_add,
        mul_comm (B ^ (P.natDegree * n))]
      refine mul_le_mul ?_ (hpb z hz) (norm_nonneg _) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hB _ (hqe z hz)) _).trans
        (pow_le_pow_right₀ h1 ha.le)

lemma prod_dist_le' (hP : P.Monic) (hd : 2 ≤ P.natDegree) (hE : ∀ z ∈ E, P.eval z ∈ E)
    (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (n : ℕ) {N : ℕ} (hN : N = P.natDegree ^ n)
    (z : Fin N → ℂ) (hz : ∀ i, z i ∈ E) :
    ∏ p ∈ Finset.univ.sigma (fun i : Fin N => Finset.Ioi i), ‖z p.1 - z p.2‖
      ≤ (N.factorial : ℝ) * (B ^ (P.natDegree * n)) ^ N := by
  choose p hp hpd hb using fun k : Fin N => exists_monic' hP hd hE hB h1 n k (hN ▸ k.2)
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z p hpd hp
  have h2 := Matrix.det_le (A := Matrix.of fun i j => (p j).eval (z i))
    (abv := NormedField.toAbsoluteValue ℂ) (x := B ^ (P.natDegree * n)) (fun i j => hb j _ (hz i))
  rw [← h, Matrix.det_vandermonde, Fintype.card_fin, nsmul_eq_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  change _ = ‖(∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i) : ℂ)‖
  rw [Finset.prod_sigma, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]
  exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

end Polys

/-- Capacity at most one, for a bounded set mapped into itself by a monic polynomial. -/
theorem cap_le_one' {P : ℂ[X]} {E : Set ℂ} {B : ℝ} (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hE : ∀ z ∈ E, P.eval z ∈ E) (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) : RUBIN55.cap E ≤ 1 := by
  refine iSup_le fun μ => iSup_le fun hPr => iSup_le fun hnull => ?_
  have hμ : ∀ᵐ z ∂μ, z ∈ E := by rw [ae_iff]; exact hnull
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx1, hx⟩ := exists_between hcon
  have hxt : x ≠ ⊤ := (hx.trans_le le_top).ne
  have hxr : 1 < x.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hxt).2 hx1
  have hδ0 : 0 < Real.log x.toReal := Real.log_pos hxr
  have hδ : ∀ M : ℕ, Real.log x.toReal ≤ ∫ p, RUBIN55.ker M p ∂(μ.prod μ) := fun M => by
    have h2 := hx.le.trans (iInf_le _ M)
    rw [integral_prod _ (RUBIN55.integrable_ker hB h1 hμ M)]
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact (ENNReal.le_ofReal_iff_toReal_le hxt (Real.exp_pos _).le).1 h2
  set δ := Real.log x.toReal
  set d := P.natDegree with hdd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set L := Real.log d + d * Real.log B with hL
  have hL0 : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith))
    (mul_nonneg (by linarith) (Real.log_nonneg h1))
  have hfin : ∀ n : ℕ, 1 ≤ n → δ ≤ 4 * L * ((n : ℝ) ^ 1 / (d : ℝ) ^ n) := fun n hn => by
    obtain ⟨N, hN⟩ : ∃ N, N = d ^ n := ⟨_, rfl⟩
    have h2 := RUBIN55.card_mul_le hB h1 hμ (N := N)
      (fun z hz => prod_dist_le' hP hd hE hB h1 n hN z hz) hδ
    have hNr : (N : ℝ) = (d : ℝ) ^ n := by rw [hN]; push_cast; rfl
    have hf : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have hB0 : 0 < B := by linarith
    have hN2 : (2 : ℝ) ≤ N := by
      rw [hNr]
      calc (2 : ℝ) ≤ (d : ℝ) ^ 1 := by rw [pow_one]; exact hd2
        _ ≤ (d : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
    have hN0 : (0 : ℝ) < N := by linarith
    have h3 := h2.trans (mul_le_mul_of_nonneg_right hf (by positivity))
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, hNr, Real.log_pow, ← hNr] at h3
    have h4 := RUBIN55.card_pairs N
    push_cast at h3
    have h5 : (N : ℝ) * ((N - 1) * δ) ≤ N * (2 * n * L) := by
      rw [hL]; nlinarith
    have h6 := le_of_mul_le_mul_left h5 hN0
    rw [pow_one, ← hNr, ← mul_div_assoc, le_div_iff₀ hN0]
    nlinarith
  have ht : Tendsto (fun n : ℕ => 4 * L * ((n : ℝ) ^ 1 / (d : ℝ) ^ n)) atTop (𝓝 (4 * L * 0)) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by linarith : (1 : ℝ) < d)).const_mul _
  have := ge_of_tendsto ht (eventually_atTop.2 ⟨1, hfin⟩)
  linarith

/-- The Julia set is forward invariant. -/
lemma eval_mem_julia {P : ℂ[X]} {z : ℂ} (hz : z ∈ julia P) : P.eval z ∈ julia P := by
  constructor
  · exact map_mem_closure (f := fun x => P.eval x) P.continuous hz.1 fun y hy => eval_mem_filled.2 hy
  · intro h
    refine hz.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [P.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 h)]
      with y hy using eval_mem_filled.1 hy

/-- **Hyperbolic polynomials, normalised.** -/
theorem hyperbolic_centred {P : ℂ[X]} (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) (hJ : IsConnected (julia P))
    (hyp : Disjoint (closure (postcrit P)) (julia P)) (hne : julia P ≠ Metric.sphere 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1 + ε) ≤ widom n (julia P) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ⟩ := exists_boett hP hd hc hJ
  have hJb : Bornology.IsBounded (julia P) :=
    hψ.isBounded_filled.closure.subset fun z hz => hz.1
  obtain ⟨B, hB⟩ := hJb.exists_norm_le
  have hcap : logCap (julia P) ≤ 1 := by
    rw [← cap_eq_logCap hJb]
    exact cap_le_one' (B := max B 1) hP hd (fun z hz => eval_mem_julia hz)
      (fun z hz => (hB z hz).trans (le_max_left _ _)) (le_max_right _ _)
  have hs : NearOne P := by
    intro ε hε
    obtain ⟨n, hn, hlt⟩ := hcon ε hε
    have h1 : RUBIN55.chebNorm n (julia P) ≤ widom n (julia P) := by
      rw [widom]
      calc _ = RUBIN55.chebNorm n (julia P) / 1 := (div_one _).symm
        _ ≤ _ := ENNReal.div_le_div_left (pow_le_one' hcap n) _
    have h2 := h1.trans_lt hlt
    rw [RUBIN55.chebNorm] at h2
    simp only [iInf_lt_iff] at h2
    obtain ⟨T, hT, hTn, hTb⟩ := h2
    refine ⟨T, hT, by omega, fun z hz => ?_⟩
    have h3 : ‖T.eval z‖ₑ ≤ ENNReal.ofReal (1 + ε) :=
      (le_iSup₂ (f := fun z (_ : z ∈ julia P) => ‖T.eval z‖ₑ) z hz).trans hTb.le
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h3
  obtain ⟨c, hc0⟩ : ∃ c, P.derivative.eval c = 0 := by
    have h1 : P.derivative.degree ≠ 0 := by
      intro h0
      have h2 : P.derivative.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.2 h0.le
      rw [natDegree_derivative] at h2
      omega
    exact IsAlgClosed.exists_root _ h1
  have hcK := crit_mem_filled hP hd hc hJ hc0
  refine hne (rigid hψ ⟨c, hcK⟩ hyp hs ⟨c, hcK, fun hcJ => ?_⟩)
  exact Set.disjoint_left.1 hyp (subset_closure ⟨c, 0, hc0, by simp⟩) (eval_mem_julia hcJ)

end WidomJulia

#print axioms WidomJulia.hyperbolic_centred
