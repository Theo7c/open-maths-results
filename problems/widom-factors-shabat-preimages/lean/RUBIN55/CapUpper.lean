import RUBIN55.Cap

/-! Fourth step, upper half: a bounded set mapped into itself by `z² + c` has capacity at most one.
Vandermonde determinants in products of iterates, averaged over `μ^N`. Not Problem 5.5.
See PROBE.md. -/

open Set Filter Topology MeasureTheory Polynomial

namespace RUBIN55

section Polys
variable {c : ℂ} {E : Set ℂ} {B : ℝ}

/-- Iterates of `z² + c` are monic of degree `2^n` and map `E` into itself. -/
lemma exists_iterate (hE : ∀ z ∈ E, z ^ 2 + c ∈ E) (n : ℕ) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = 2 ^ n ∧ ∀ z ∈ E, q.eval z ∈ E := by
  induction n with
  | zero => exact ⟨X, monic_X, by simp, fun z hz => by simpa using hz⟩
  | succ n ih =>
    obtain ⟨q, hq, hd, he⟩ := ih
    have h2 : (q ^ 2).natDegree = 2 ^ (n + 1) := by rw [hq.natDegree_pow, hd]; ring
    refine ⟨q ^ 2 + C c, monic_of_natDegree_le_of_coeff_eq_one (2 ^ (n + 1)) ?_ ?_, ?_, ?_⟩
    · exact (natDegree_add_C).le.trans h2.le
    · rw [coeff_add, coeff_C_of_ne_zero (by positivity), add_zero, ← h2]
      exact (hq.pow 2).coeff_natDegree
    · rw [natDegree_add_C, h2]
    · intro z hz; simpa using hE _ (he z hz)

/-- A monic polynomial of each degree `k < 2^n`, bounded by `B^n` on `E`. -/
lemma exists_monic (hE : ∀ z ∈ E, z ^ 2 + c ∈ E) (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (n : ℕ) :
    ∀ k < 2 ^ n, ∃ p : ℂ[X], p.Monic ∧ p.natDegree = k ∧ ∀ z ∈ E, ‖p.eval z‖ ≤ B ^ n := by
  induction n with
  | zero => intro k hk; exact ⟨1, monic_one, by simp at hk; simp [hk], by simp⟩
  | succ n ih =>
    intro k hk
    rcases lt_or_ge k (2 ^ n) with h | h
    · obtain ⟨p, hp, hd, hb⟩ := ih k h
      exact ⟨p, hp, hd, fun z hz => (hb z hz).trans (pow_le_pow_right₀ h1 n.le_succ)⟩
    · obtain ⟨p, hp, hd, hb⟩ := ih (k - 2 ^ n) (by rw [pow_succ] at hk; omega)
      obtain ⟨q, hq, hqd, hqe⟩ := exists_iterate hE n
      refine ⟨q * p, hq.mul hp, by rw [hq.natDegree_mul hp, hqd, hd]; omega, fun z hz => ?_⟩
      rw [eval_mul, norm_mul, pow_succ, mul_comm (B ^ n)]
      exact mul_le_mul (hB _ (hqe z hz)) (hb z hz) (norm_nonneg _) (by linarith)

/-- The product of all distances between `2^n` points of `E`. -/
lemma prod_dist_le (hE : ∀ z ∈ E, z ^ 2 + c ∈ E) (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (n : ℕ)
    (z : Fin (2 ^ n) → ℂ) (hz : ∀ i, z i ∈ E) :
    ∏ p ∈ Finset.univ.sigma (fun i : Fin (2 ^ n) => Finset.Ioi i), ‖z p.1 - z p.2‖
      ≤ ((2 ^ n).factorial : ℝ) * (B ^ n) ^ (2 ^ n) := by
  choose p hp hd hb using fun k : Fin (2 ^ n) => exists_monic hE hB h1 n k k.2
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z p hd hp
  have h2 := Matrix.det_le (A := Matrix.of fun i j => (p j).eval (z i))
    (abv := NormedField.toAbsoluteValue ℂ) (x := B ^ n) (fun i j => hb j _ (hz i))
  rw [← h, Matrix.det_vandermonde, Fintype.card_fin, nsmul_eq_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  change _ = ‖(∏ i : Fin (2 ^ n), ∏ j ∈ Finset.Ioi i, (z j - z i) : ℂ)‖
  rw [Finset.prod_sigma, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]
  exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

end Polys

/-- Adding a small `t` to every factor changes a bounded product by at most `C t`. -/
lemma prod_add_le {ι : Type*} (D : ℝ) (hD : 0 ≤ D) (s : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ι → ℝ) (t : ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ D) → 0 ≤ t → t ≤ 1 →
      ∏ i ∈ s, (a i + t) ≤ ∏ i ∈ s, a i + t * C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨D * C + D ^ s.card + C, by positivity, fun a t ha h0 h1 => ?_⟩
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hP : ∏ i ∈ s, a i ≤ D ^ s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => (ha i).1) fun i _ => (ha i).2
    have e1 := mul_le_mul_of_nonneg_left (h a t ha h0 h1) (add_nonneg (ha j).1 h0)
    have e2 : a j * (t * C) ≤ D * (t * C) :=
      mul_le_mul_of_nonneg_right (ha j).2 (by positivity)
    have e3 := mul_le_mul_of_nonneg_left hP h0
    have e4 : t * (t * C) ≤ 1 * (t * C) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith

/-- The cut-off kernel. -/
noncomputable def ker (M : ℕ) (p : ℂ × ℂ) : ℝ :=
  Real.log (max ‖p.1 - p.2‖ (Real.exp (-(M : ℝ))))

lemma continuous_ker (M : ℕ) : Continuous (ker M) :=
  ((continuous_fst.sub continuous_snd).norm.max continuous_const).log
    fun _ => (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'

section Average
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {E : Set ℂ} {B : ℝ}

lemma integrable_ker (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (hμ : ∀ᵐ z ∂μ, z ∈ E) (M : ℕ) :
    Integrable (ker M) (μ.prod μ) := by
  have ha : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ E := Measure.quasiMeasurePreserving_fst.ae hμ
  have hb : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ E := Measure.quasiMeasurePreserving_snd.ae hμ
  refine Integrable.of_bound (continuous_ker M).aestronglyMeasurable (M + Real.log (2 * B)) ?_
  filter_upwards [ha, hb] with p hp hq
  have h2B : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have hle : max ‖p.1 - p.2‖ (Real.exp (-(M : ℝ))) ≤ 2 * B := by
    refine max_le ((norm_sub_le _ _).trans (by linarith [hB _ hp, hB _ hq])) ?_
    exact (Real.exp_le_one_iff.2 (by linarith)).trans (by linarith)
  have hu := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right ‖p.1 - p.2‖ _)) hle
  have hl := Real.log_le_log (Real.exp_pos _) (le_max_right ‖p.1 - p.2‖ (Real.exp (-(M : ℝ))))
  rw [Real.log_exp] at hl
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [ker] <;> linarith

lemma measurePreserving_pair {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x : ι → ℂ => (x i, x j)) (Measure.pi fun _ => μ) (μ.prod μ) := by
  refine ⟨by fun_prop, ?_⟩
  have h := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => (id : ℂ → ℂ))
    fun _ => aemeasurable_id).indepFun hij
  simp only [id] at h
  have hm : ∀ k : ι, AEMeasurable (fun x : ι → ℂ => x k) (Measure.pi fun _ : ι => μ) :=
    fun k => (measurable_pi_apply k).aemeasurable
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hm i) (hm j)] at h
  rw [h]
  congr 1
  · exact (measurePreserving_eval (fun _ : ι => μ) i).map_eq
  · exact (measurePreserving_eval (fun _ : ι => μ) j).map_eq

/-- Averaging the logarithm of a product of distances over `μ^N`. -/
lemma card_mul_le {A : ℝ} (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (hμ : ∀ᵐ z ∂μ, z ∈ E) {N : ℕ}
    (hA : ∀ z : Fin N → ℂ, (∀ i, z i ∈ E) →
      ∏ p ∈ Finset.univ.sigma (fun i : Fin N => Finset.Ioi i), ‖z p.1 - z p.2‖ ≤ A)
    {δ : ℝ} (hδ : ∀ M, δ ≤ ∫ p, ker M p ∂(μ.prod μ)) :
    Real.exp ((Finset.univ.sigma (fun i : Fin N => Finset.Ioi i)).card * δ) ≤ A := by
  set S := Finset.univ.sigma (fun i : Fin N => Finset.Ioi i) with hS
  obtain ⟨C, hC, hprod⟩ := prod_add_le (2 * B) (by linarith) S
  have hne : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp => by
    simp only [hS, Finset.mem_sigma, Finset.mem_Ioi] at hp; exact hp.2.ne
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => μ), ∀ i, x i ∈ E :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hμ
  have key : ∀ M : ℕ, Real.exp (S.card * δ) ≤ A + Real.exp (-(M : ℝ)) * C := fun M => by
    have hint : ∀ p ∈ S, Integrable (fun x : Fin N → ℂ => ker M (x p.1, x p.2))
        (Measure.pi fun _ => μ) := fun p hp =>
      (measurePreserving_pair (hne p hp)).integrable_comp_of_integrable
        (integrable_ker hB h1 hμ M)
    have hval : ∀ p ∈ S, ∫ x : Fin N → ℂ, ker M (x p.1, x p.2) ∂(Measure.pi fun _ => μ)
        = ∫ q, ker M q ∂(μ.prod μ) := fun p hp => by
      have hm := measurePreserving_pair (μ := μ) (hne p hp)
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
        (continuous_ker M).aestronglyMeasurable]
    have hle : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => μ),
        ∑ p ∈ S, ker M (x p.1, x p.2) ≤ Real.log (A + Real.exp (-(M : ℝ)) * C) := by
      filter_upwards [hall] with x hx
      have hpos : ∀ p ∈ S, 0 < max ‖x p.1 - x p.2‖ (Real.exp (-(M : ℝ))) := fun p _ =>
        lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
      simp only [ker]
      rw [← Real.log_prod fun p hp => (hpos p hp).ne']
      refine Real.log_le_log (Finset.prod_pos hpos) ?_
      refine (Finset.prod_le_prod₀ (fun p hp => (hpos p hp).le) fun p _ =>
        max_le_add_of_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      refine (hprod (fun p => ‖x p.1 - x p.2‖) _ (fun p => ⟨norm_nonneg _, ?_⟩)
        (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by simp))).trans
        (add_le_add (hA x hx) le_rfl)
      exact (norm_sub_le _ _).trans (by linarith [hB _ (hx p.1), hB _ (hx p.2)])
    have h3 := integral_mono_ae (integrable_finsetSum S hint) (integrable_const _) hle
    rw [integral_finsetSum S hint, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul] at h3
    have h4 : (S.card : ℝ) * δ ≤ Real.log (A + Real.exp (-(M : ℝ)) * C) :=
      (mul_le_mul_of_nonneg_left (hδ M) (Nat.cast_nonneg _)).trans h3
    have hA0 : 0 < A + Real.exp (-(M : ℝ)) * C := by
      obtain ⟨x, hx⟩ := hall.exists
      have hpos : 0 < ∏ p ∈ S, (‖x p.1 - x p.2‖ + Real.exp (-(M : ℝ))) :=
        Finset.prod_pos fun p _ => by positivity
      refine hpos.trans_le ((hprod (fun p => ‖x p.1 - x p.2‖) _ (fun p => ⟨norm_nonneg _, ?_⟩)
        (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by simp))).trans
        (add_le_add (hA x hx) le_rfl))
      exact (norm_sub_le _ _).trans (by linarith [hB _ (hx p.1), hB _ (hx p.2)])
    exact (Real.le_log_iff_exp_le hA0).1 h4
  have ht : Tendsto (fun M : ℕ => A + Real.exp (-(M : ℝ)) * C) atTop (𝓝 (A + 0 * C)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const C).const_add A
  simpa using ge_of_tendsto' ht key

end Average

lemma card_pairs (N : ℕ) :
    ((Finset.univ.sigma (fun i : Fin N => Finset.Ioi i)).card : ℝ) * 2 = N * (N - 1) := by
  rw [Finset.card_sigma]
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, Finset.sum_range_reflect (fun i => i) N]
  have := Finset.sum_range_id_mul_two N
  rcases N with _ | N
  · simp
  · have h : ((∑ i ∈ Finset.range (N + 1), i : ℕ) : ℝ) * 2 = ((N + 1) * N : ℕ) := by
      exact_mod_cast this
    rw [h]; push_cast; ring

/-- The upper half of `CapOne`, for any bounded set mapped into itself by `z² + c`. -/
theorem cap_le_one {c : ℂ} {E : Set ℂ} {B : ℝ} (hE : ∀ z ∈ E, z ^ 2 + c ∈ E)
    (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) : cap E ≤ 1 := by
  refine iSup_le fun μ => iSup_le fun hP => iSup_le fun hnull => ?_
  have hμ : ∀ᵐ z ∂μ, z ∈ E := by rw [ae_iff]; exact hnull
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx1, hx⟩ := exists_between hcon
  have hxt : x ≠ ⊤ := (hx.trans_le le_top).ne
  have hxr : 1 < x.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hxt).2 hx1
  have hδ0 : 0 < Real.log x.toReal := Real.log_pos hxr
  have hδ : ∀ M : ℕ, Real.log x.toReal ≤ ∫ p, ker M p ∂(μ.prod μ) := fun M => by
    have h2 := hx.le.trans (iInf_le _ M)
    rw [integral_prod _ (integrable_ker hB h1 hμ M)]
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact (ENNReal.le_ofReal_iff_toReal_le hxt (Real.exp_pos _).le).1 h2
  set δ := Real.log x.toReal
  set L := Real.log 2 + Real.log B with hL
  have hL0 : 0 ≤ L := add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg h1)
  have hfin : ∀ n : ℕ, 1 ≤ n → δ ≤ 4 * L * ((n : ℝ) ^ 1 / 2 ^ n) := fun n hn => by
    have h2 := card_mul_le hB h1 hμ (fun z hz => prod_dist_le hE hB h1 n z hz) hδ
    have hf : ((2 ^ n).factorial : ℝ) ≤ (2 ^ n) ^ (2 ^ n) := by
      exact_mod_cast Nat.factorial_le_pow (2 ^ n)
    have hB0 : 0 < B := by linarith
    have h3 := h2.trans (mul_le_mul_of_nonneg_right hf (by positivity))
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h3
    have h4 := card_pairs (2 ^ n)
    push_cast at h3 h4
    have hN : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    set N : ℝ := 2 ^ n
    have h5 : N * ((N - 1) * δ) ≤ N * (2 * n * L) := by
      rw [hL]; nlinarith
    have h6 := le_of_mul_le_mul_left h5 (by linarith)
    rw [pow_one, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith
  have ht : Tendsto (fun n : ℕ => 4 * L * ((n : ℝ) ^ 1 / 2 ^ n)) atTop (𝓝 (4 * L * 0)) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).const_mul _
  have := ge_of_tendsto ht (eventually_atTop.2 ⟨1, hfin⟩)
  linarith

end RUBIN55

#print axioms RUBIN55.cap_le_one
