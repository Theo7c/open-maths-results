import WidomJulia.Extend

/-! Bernstein–Walsh for a polynomial that is bounded on the Julia set, and the mean square on
circles: if the bound is close to `1`, the polynomial is close to a power of the exterior
coordinate on most of every circle. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

namespace Boett
variable {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ)
include h

lemma not_mem {w : ℂ} (hw : 1 < ‖w‖) : ψ w ∉ filled P := by
  have : ψ w ∈ (filled P)ᶜ := by rw [h.compl_filled]; exact ⟨w, hw, rfl⟩
  exact this

lemma exists_of_not_mem {z : ℂ} (hz : z ∉ filled P) : ∃ w : ℂ, 1 < ‖w‖ ∧ ψ w = z := by
  have : z ∈ (filled P)ᶜ := hz
  rw [h.compl_filled] at this
  exact this

/-- The exterior coordinate is bounded on bounded sets. -/
lemma exists_bound (R : ℝ) : ∃ V : ℝ, 1 ≤ V ∧ ∀ w : ℂ, 1 < ‖w‖ → ‖ψ w‖ ≤ R → ‖w‖ ≤ V := by
  obtain ⟨S, hS1, hS⟩ := exists_near h.lim
  refine ⟨max S (R + 1), hS1.trans (le_max_left _ _), fun w _ hR => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := hS w ((le_max_left _ _).trans hcon.le)
  have h2 := norm_sub_norm_le w (ψ w)
  rw [norm_sub_rev] at h2
  linarith [le_max_right S (R + 1)]

/-- Points `ψ w` with `|w|` close to `1` are close to the filled Julia set. -/
lemma near_K {O : Set ℂ} (hO : IsOpen O) (hK : filled P ⊆ O) :
    ∃ r : ℝ, 1 < r ∧ ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ r → ψ w ∈ O := by
  obtain ⟨C, hC⟩ := exists_cover h.diff h.lim 2 (by norm_num)
  have hcomp : IsCompact (closedBall (0 : ℂ) C ∩ Oᶜ) :=
    (isCompact_closedBall _ _).inter_right hO.isClosed_compl
  obtain ⟨t, ht⟩ := hcomp.elim_directed_cover
    (fun n : ℕ => ψ '' {w | 1 + 1 / ((n : ℝ) + 1) < ‖w‖})
    (fun n => by
      have hsub : {w : ℂ | 1 + 1 / ((n : ℝ) + 1) < ‖w‖} ⊆ {w | 1 < ‖w‖} := fun w hw => by
        have h1 : 1 + 1 / ((n : ℝ) + 1) < ‖w‖ := hw
        have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        exact show 1 < ‖w‖ by linarith
      exact isOpen_image_of_inj (isOpen_ext _) (h.diff.mono hsub) (h.inj.mono hsub))
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := h.exists_of_not_mem fun hzK => hz.2 (hK hzK)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw)
      exact mem_iUnion.2 ⟨n, w, show 1 + 1 / ((n : ℝ) + 1) < ‖w‖ by linarith, rfl⟩)
    (directed_of_isDirected_le fun a b hab => image_mono fun w hw => by
      have h1 : 1 + 1 / ((a : ℝ) + 1) < ‖w‖ := hw
      have h2 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
      exact show 1 + 1 / ((b : ℝ) + 1) < ‖w‖ by linarith)
  have hpos : 0 < 1 / ((t : ℝ) + 1) := by positivity
  have hle : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  refine ⟨1 + 1 / ((t : ℝ) + 1), by linarith, fun w hw hwr => ?_⟩
  by_contra hcon
  have hball : ψ w ∈ closedBall (0 : ℂ) C := by
    rw [mem_closedBall_zero_iff]
    by_contra hbig
    obtain ⟨v, hv, hvw⟩ := hC (ψ w) (not_le.1 hbig)
    have : v = w := h.inj (show 1 < ‖v‖ by linarith) hw hvw
    rw [this] at hv; linarith
  obtain ⟨v, hv, hvw⟩ := ht ⟨hball, hcon⟩
  have hv' : 1 + 1 / ((t : ℝ) + 1) < ‖v‖ := hv
  have : v = w := h.inj (show 1 < ‖v‖ by linarith) hw hvw
  rw [this] at hv'; linarith

/-- The maximum principle on the filled Julia set. -/
lemma le_on_filled {T : ℂ[X]} {M : ℝ} (hM : ∀ z ∈ julia P, ‖T.eval z‖ ≤ M) :
    ∀ z ∈ filled P, ‖T.eval z‖ ≤ M := by
  intro z hz
  by_cases hi : z ∈ interior (filled P)
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => T.eval z)
      (h.isBounded_filled.subset interior_subset) T.differentiable.diffContOnCl
      (fun y hy => hM y ?_) (subset_closure hi)
    exact frontier_interior_subset hy
  · exact hM z ⟨subset_closure hz, hi⟩

end Boett

/-- `T(ψ(1/u)) uⁿ`, a holomorphic function of `u` in the unit disc with value `1` at `0`. -/
noncomputable def wq (T : ℂ[X]) (ψ : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (T.natDegree + 1), T.coeff i * RUBIN55.HH ψ u ^ i * u ^ (T.natDegree - i)

lemma wq_zero {T : ℂ[X]} (hT : T.Monic) (ψ : ℂ → ℂ) : wq T ψ 0 = 1 := by
  rw [wq, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [hT.coeff_natDegree, RUBIN55.HH]
  · intro i hi
    have := Finset.mem_range.1 hi
    rw [zero_pow (by omega), mul_zero]

lemma wq_eq (T : ℂ[X]) (ψ : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    T.eval (ψ w) = wq T ψ w⁻¹ * w ^ T.natDegree := by
  rw [wq, Finset.sum_mul, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ T.natDegree := by have := Finset.mem_range.1 hi; omega
  simp only [RUBIN55.HH, inv_eq_zero, hw, ite_false, inv_inv]
  have e : w ^ T.natDegree = w ^ i * w ^ (T.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [e, mul_pow, inv_pow, inv_pow]; field_simp

lemma wq_diff {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) (T : ℂ[X]) :
    DifferentiableOn ℂ (wq T ψ) (ball 0 1) := by
  have hH := HH_diff' one_pos h.diff h.lim
  rw [inv_one] at hH
  unfold wq
  exact DifferentiableOn.fun_sum fun i _ => ((hH.pow i).const_mul _).mul
    (differentiable_pow _).differentiableOn

/-- Bernstein–Walsh. -/
lemma wq_le {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) {T : ℂ[X]} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ julia P, ‖T.eval z‖ ≤ M) {u : ℂ} (hu : ‖u‖ < 1) : ‖wq T ψ u‖ ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr1, hr⟩ := h.near_K (O := {z | ‖T.eval z‖ < M + ε})
    (isOpen_lt (by fun_prop) continuous_const)
    (fun z hz => (h.le_on_filled hM z hz).trans_lt (by linarith))
  have hr0 : 0 < r := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hu (inv_lt_one_of_one_lt₀ hr1))
  have hsu : ‖u‖ < s := (le_max_left _ _).trans_lt hs1
  have hsr : r⁻¹ < s := (le_max_right _ _).trans_lt hs1
  have hs0 : 0 < s := (inv_pos.2 hr0).trans hsr
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) s) isBounded_ball
    ?_ (fun z hz => ?_) (subset_closure (by simpa using hsu))
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hs0.ne']
    exact (wq_diff h T).mono (closedBall_subset_ball hs2)
  · rw [frontier_ball _ hs0.ne', mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact hs0)
    have e := wq_eq T ψ (inv_ne_zero hz0)
    rw [inv_inv] at e
    have hzi : ‖z⁻¹‖ = s⁻¹ := by rw [norm_inv, hz]
    have hb : ‖T.eval (ψ z⁻¹)‖ < M + ε := hr z⁻¹ (by rw [hzi]; exact (one_lt_inv₀ hs0).2 hs2)
      (by rw [hzi]; exact (inv_lt_of_inv_lt₀ hr0 hsr).le)
    rw [e, norm_mul, norm_pow, hzi] at hb
    have h1 : 1 ≤ s⁻¹ ^ T.natDegree := one_le_pow₀ ((one_le_inv₀ hs0).2 hs2.le)
    nlinarith [norm_nonneg (wq T ψ z)]

/-- Mean square of `q - 1` on the unit circle. -/
lemma mean_sq {q : ℂ → ℂ} {R M : ℝ} (hR : 1 < R) (hq : DifferentiableOn ℂ q (ball 0 R))
    (h0 : q 0 = 1) (hM : ∀ u : ℂ, ‖u‖ = 1 → ‖q u‖ ≤ M) :
    CircleIntegrable (fun u => ‖q u - 1‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun u => ‖q u - 1‖ ^ 2) 0 1 ≤ M ^ 2 - 1 := by
  have hc : ContinuousOn q (sphere 0 1) :=
    hq.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR))
  have i1 : CircleIntegrable (fun u => ‖q u - 1‖ ^ 2) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (by fun_prop)
  refine ⟨i1, ?_⟩
  have hmv : Real.circleAverage q 0 1 = 1 := by
    rw [DiffContOnCl.circleAverage, h0]
    refine DifferentiableOn.diffContOnCl ?_
    rw [abs_one, closure_ball _ one_ne_zero]
    exact hq.mono (closedBall_subset_ball hR)
  have iq : CircleIntegrable q 0 1 := ContinuousOn.circleIntegrable zero_le_one hc
  have hre : Real.circleAverage (fun u => (q u).re) 0 1 = 1 := by
    have := Complex.reCLM.circleAverage_comp_comm iq
    rw [hmv] at this
    simpa [Function.comp_def] using this
  have i2 : CircleIntegrable (fun u => (q u).re) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (Complex.continuous_re.comp_continuousOn hc)
  have i3 : CircleIntegrable (fun u => M ^ 2 + 1 - 2 * (q u).re) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      (continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc)))
  have hle : Real.circleAverage (fun u => ‖q u - 1‖ ^ 2) 0 1
      ≤ Real.circleAverage (fun u => M ^ 2 + 1 - 2 * (q u).re) 0 1 := by
    refine Real.circleAverage_mono i1 i3 fun u hu => ?_
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hM u hu1) 2
    have e : ‖q u - 1‖ ^ 2 = ‖q u‖ ^ 2 + 1 - 2 * (q u).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    simp only [e]; linarith
  refine hle.trans (le_of_eq ?_)
  have i4 : CircleIntegrable (fun u => 2 * (q u).re) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc))
  rw [Real.circleAverage_fun_sub (circleIntegrable_const _ _ _) i4, Real.circleAverage_const]
  have e2 : Real.circleAverage (fun u => 2 * (q u).re) 0 1 = 2 * 1 := by
    have := Real.circleAverage_fun_smul (a := (2 : ℝ)) (f := fun u => (q u).re) (c := 0) (R := 1)
    simp only [smul_eq_mul] at this
    rw [this, hre]
  rw [e2]; ring

/-- One rotation that is good for finitely many points. -/
lemma pick {q : ℂ → ℂ} {M : ℝ} (hq : DifferentiableOn ℂ q (ball 0 1)) (h0 : q 0 = 1)
    (hM : ∀ u : ℂ, ‖u‖ < 1 → ‖q u‖ ≤ M) (u : ℕ → ℂ) (hu : ∀ i, ‖u i‖ < 1) (N : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i < N, ‖q (ω * u i) - 1‖ ^ 2 ≤ N * (M ^ 2 - 1) := by
  have key : ∀ i, CircleIntegrable (fun ω => ‖q (ω * u i) - 1‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun ω => ‖q (ω * u i) - 1‖ ^ 2) 0 1 ≤ M ^ 2 - 1 := fun i => by
    obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ R * ‖u i‖ ≤ 1 := by
      rcases (norm_nonneg (u i)).eq_or_lt with h | h
      · exact ⟨2, by norm_num, by rw [← h]; norm_num⟩
      · exact ⟨‖u i‖⁻¹, (one_lt_inv₀ h).2 (hu i), (inv_mul_cancel₀ h.ne').le⟩
    refine mean_sq (q := fun ω => q (ω * u i)) hR1 ?_ (by simpa using h0) fun ω hω => ?_
    · refine hq.comp (differentiable_id.mul_const _).differentiableOn fun ω hω => ?_
      rw [mem_ball_zero_iff] at hω ⊢
      simp only [norm_mul]
      rcases (norm_nonneg (u i)).eq_or_lt with h | h
      · rw [← h]; norm_num
      · exact (mul_lt_mul_of_pos_right hω h).trans_le hR
    · refine hM _ ?_
      rw [norm_mul, hω, one_mul]; exact hu i
  have hsum := Real.circleAverage_fun_sum (s := Finset.range N)
    (f := fun i ω => ‖q (ω * u i) - 1‖ ^ 2) (c := 0) (R := 1) fun i _ => (key i).1
  have hle : Real.circleAverage (fun ω => ∑ i ∈ Finset.range N, ‖q (ω * u i) - 1‖ ^ 2) 0 1
      ≤ N * (M ^ 2 - 1) := by
    rw [hsum]
    refine (Finset.sum_le_sum fun i _ => (key i).2).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  by_contra hcon
  push Not at hcon
  have hint : CircleIntegrable (fun ω => ∑ i ∈ Finset.range N, ‖q (ω * u i) - 1‖ ^ 2) 0 1 :=
    CircleIntegrable.fun_sum _ fun i _ => (key i).1
  -- on the whole circle the sum exceeds the mean
  have hgt : ∀ ω : ℂ, ‖ω‖ = 1 →
      N * (M ^ 2 - 1) < ∑ i ∈ Finset.range N, ‖q (ω * u i) - 1‖ ^ 2 := fun ω hω => by
    obtain ⟨i, hi, hlt⟩ := hcon ω hω
    exact hlt.trans_le (Finset.single_le_sum (f := fun i => ‖q (ω * u i) - 1‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_range.2 hi))
  have hcs : ContinuousOn (fun ω => ∑ i ∈ Finset.range N, ‖q (ω * u i) - 1‖ ^ 2) (sphere 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have : ContinuousOn (fun ω => q (ω * u i)) (sphere 0 1) :=
      hq.continuousOn.comp (by fun_prop) fun ω hω => by
        rw [mem_sphere_zero_iff_norm] at hω
        rw [mem_ball_zero_iff, norm_mul, hω, one_mul]; exact hu i
    exact (this.sub continuousOn_const).norm.pow 2
  obtain ⟨ω0, hω0, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    ⟨1, by simp⟩ hcs
  have h1 := hgt ω0 (by simpa using hω0)
  have h2 := Real.circleAverage_mono (circleIntegrable_const
    (∑ i ∈ Finset.range N, ‖q (ω0 * u i) - 1‖ ^ 2) 0 1) hint fun ω hω => by
      rw [abs_one] at hω; exact hmin hω
  rw [Real.circleAverage_const] at h2
  linarith

/-- Montel's theorem in the form needed: a uniformly bounded sequence on a disc has a subsequence
that converges, also along convergent sequences of points, to a holomorphic function. -/
lemma montel {z0 : ℂ} {δ C : ℝ} (hδ : 0 < δ) {S : ℕ → ℂ → ℂ}
    (hS : ∀ᶠ j in atTop, DifferentiableOn ℂ (S j) (ball z0 δ) ∧ ∀ z ∈ ball z0 δ, ‖S j z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (F : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ F (ball z0 δ) ∧
      (∀ z ∈ ball z0 δ, ‖F z‖ ≤ C) ∧
      ∀ z ∈ ball z0 δ, ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 z) →
        Tendsto (fun j => S (φ j) (y j)) atTop (𝓝 (F z)) := by
  let a : ℕ → ℕ → ℂ := fun j k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (S j) z0
  have hC0 : 0 ≤ C := by
    obtain ⟨j, hj⟩ := hS.exists
    exact (norm_nonneg _).trans (hj.2 z0 (mem_ball_self hδ))
  have ha : ∀ᶠ j in atTop, ∀ k, ‖a j k‖ ≤ C / δ ^ k := by
    filter_upwards [hS] with j hj k
    have hr : ∀ r : ℝ, 0 < r → r < δ → ‖a j k‖ ≤ C / r ^ k := fun r hr0 hr => by
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr0
        (f := S j) (c := z0) (C := C) (by
          refine DifferentiableOn.diffContOnCl ?_
          rw [closure_ball _ hr0.ne']
          exact hj.1.mono (closedBall_subset_ball hr))
        fun z hz => hj.2 z (closedBall_subset_ball hr (sphere_subset_closedBall hz))
      simp only [a]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      rw [inv_mul_le_iff₀ hf]
      exact h1.trans (le_of_eq (by ring))
    have ht : Tendsto (fun r : ℝ => C / r ^ k) (𝓝[<] δ) (𝓝 (C / δ ^ k)) := by
      have : ContinuousAt (fun r : ℝ => C / r ^ k) δ :=
        continuousAt_const.div (continuousAt_id.pow k) (pow_ne_zero k hδ.ne')
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hδ] with r hr' using hr r hr'.1 hr'.2
  have hcomp : IsCompact (Set.pi univ fun k : ℕ => closedBall (0 : ℂ) (C / δ ^ k)) :=
    isCompact_univ_pi fun k => isCompact_closedBall _ _
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (ha.and hS)
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun j => a (j + j0)) fun j k _ => by
    rw [mem_closedBall_zero_iff]; exact (hj0 (j + j0) (Nat.le_add_left _ _)).1 k
  have hbk : ∀ k, ‖b k‖ ≤ C / δ ^ k := fun k => by simpa using hb k (mem_univ k)
  have hlimk : ∀ k, Tendsto (fun j => a (φ j + j0) k) atTop (𝓝 (b k)) := fun k =>
    (tendsto_pi_nhds.1 hlim) k
  have hconv : ∀ z ∈ ball z0 δ, ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 z) →
      Tendsto (fun j => S (φ j + j0) (y j)) atTop (𝓝 (∑' k, b k * (z - z0) ^ k)) := by
    intro z hz y hy
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_iff_norm.1 hz)
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hr1.le
    have hsm : Summable fun k : ℕ => C * (r / δ) ^ k :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hδ).2 hr2)).mul_left C
    have hyr : ∀ᶠ j in atTop, ‖y j - z0‖ < r :=
      ((hy.sub_const z0).norm).eventually_lt_const hr1
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (j : ℕ) (k : ℕ) => a (φ j + j0) k * (y j - z0) ^ k)
      (g := fun k => b k * (z - z0) ^ k) hsm
      (fun k => (hlimk k).mul ((hy.sub_const z0).pow k)) (by
        filter_upwards [hyr] with j hj k
        rw [norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_div_right_comm]
        exact mul_le_mul ((hj0 _ (Nat.le_add_left _ _)).1 k)
          (pow_le_pow_left₀ (norm_nonneg _) hj.le k) (by positivity) (by positivity))
    refine ht.congr' ?_
    filter_upwards [hyr] with j hj
    have hs := Complex.hasSum_taylorSeries_on_ball (hj0 (φ j + j0) (Nat.le_add_left _ _)).2.1
      (z := y j) (mem_ball_iff_norm.2 (hj.trans hr2))
    rw [← hs.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [a, smul_eq_mul]; ring
  refine ⟨fun j => φ j + j0, fun z => ∑' k, b k * (z - z0) ^ k,
    fun i j hij => Nat.add_lt_add_right (hφ hij) j0, ?_, fun z hz => ?_, hconv⟩
  · intro z hz
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_iff_norm.1 hz)
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hr1.le
    have hsm : Summable fun k : ℕ => C * (r / δ) ^ k :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hδ).2 hr2)).mul_left C
    have hd := Complex.differentiableOn_tsum_of_summable_norm (U := ball z0 r)
      (F := fun k z => b k * (z - z0) ^ k) hsm (fun k => by fun_prop) isOpen_ball fun k w hw => by
        rw [norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_div_right_comm]
        exact mul_le_mul (hbk k) (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 hw).le k)
          (by positivity) (by positivity)
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hr1))).differentiableWithinAt
  · refine le_of_tendsto (hconv z hz (fun _ => z) tendsto_const_nhds).norm ?_
    exact Eventually.of_forall fun j => (hj0 _ (Nat.le_add_left _ _)).2.2 z hz

end WidomJulia

#print axioms WidomJulia.wq_le
#print axioms WidomJulia.pick
#print axioms WidomJulia.montel
