import WidomJulia.Across

/-! Once the exterior map continues across one arc, the dynamics continue it to the punctured plane,
and the Julia set is the unit circle. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

section Entire
variable {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ)
include h

/-- Continuation to discs of any size, in logarithmic coordinates. -/
lemma Boett.exists_ball {τ η : ℝ} {E : ℂ → ℂ} (hη : 0 < η)
    (hE : DifferentiableOn ℂ E (ball (τ * Complex.I) η))
    (hEψ : ∀ s ∈ ball (τ * Complex.I) η, 0 < s.re → E s = ψ (Complex.exp s)) (R : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧
      ∀ s ∈ ball (0 : ℂ) R, 0 < s.re → G s = ψ (Complex.exp s) := by
  have h2 := h.two
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((R + 2 * Real.pi) / η) hd1
  have hN : (0 : ℝ) < (d : ℝ) ^ k := by positivity
  have hNc : ((d ^ k : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (by omega : 0 < d) k).ne'
  rw [div_lt_iff₀ hη] at hk
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  set m := ⌊(d : ℝ) ^ k * τ / (2 * Real.pi)⌋ with hm
  have hm1 : (m : ℝ) * (2 * Real.pi) ≤ (d : ℝ) ^ k * τ := (le_div_iff₀ h2π).1 (Int.floor_le _)
  have hm2 : (d : ℝ) ^ k * τ < (m + 1 : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one _)
  let a : ℂ → ℂ := fun s => (s + m * (2 * Real.pi * Complex.I)) / (d ^ k : ℕ)
  have ha : ∀ s ∈ ball (0 : ℂ) R, a s ∈ ball (τ * Complex.I) η := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball_iff_norm]
    have e : a s - τ * Complex.I
        = (s - (((d : ℝ) ^ k * τ - m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) / (d ^ k : ℕ) := by
      simp only [a]; field_simp; push_cast; ring
    rw [e, norm_div, Complex.norm_natCast, Nat.cast_pow, div_lt_iff₀ hN]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    nlinarith
  refine ⟨fun s => (fun x => P.eval x)^[k] (E (a s)), ?_, fun s hs hre => ?_⟩
  · have hit : Differentiable ℂ (fun x => P.eval x)^[k] := P.differentiable.iterate k
    exact hit.comp_differentiableOn (hE.comp (by fun_prop) ha)
  · have hre' : 0 < (a s).re := by
      simp only [a]
      rw [Complex.div_natCast_re]
      refine div_pos ?_ (by exact_mod_cast pow_pos (by omega : 0 < d) k)
      simpa using hre
    try simp only
    rw [hEψ _ (ha s hs) hre', h.iterate (by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hre'),
      ← Complex.exp_nat_mul]
    congr 1
    simp only [a]
    rw [mul_div_cancel₀ _ hNc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit h in
/-- Uniqueness of the continuation. -/
lemma ball_unique {R : ℝ} {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 R))
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (hFG : ∀ s ∈ ball (0 : ℂ) R, 0 < s.re → F s = G s) : EqOn F G (ball 0 R) := by
  intro z hz
  have hR : 0 < R := (norm_nonneg z).trans_lt (by simpa using hz)
  have h1 : ((R / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  refine (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h1 ?_ hz
  filter_upwards [isOpen_ball.mem_nhds h1,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < ((R / 2 : ℝ) : ℂ).re by simpa using hR)] with s hs hs2 using hFG s hs hs2

/-- The entire continuation. -/
lemma Boett.exists_entire {τ η : ℝ} {E : ℂ → ℂ} (hη : 0 < η)
    (hE : DifferentiableOn ℂ E (ball (τ * Complex.I) η))
    (hEψ : ∀ s ∈ ball (τ * Complex.I) η, 0 < s.re → E s = ψ (Complex.exp s)) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ ∀ s : ℂ, 0 < s.re → Φ s = ψ (Complex.exp s) := by
  choose G hG hGψ using fun n : ℕ => h.exists_ball hη hE hEψ ((n : ℝ) + 1)
  have hcoh : ∀ (n m : ℕ), n ≤ m → EqOn (G n) (G m) (ball 0 ((n : ℝ) + 1)) := fun n m hnm => by
    have hsub : ball (0 : ℂ) ((n : ℝ) + 1) ⊆ ball 0 ((m : ℝ) + 1) :=
      ball_subset_ball (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
                           linarith)
    exact ball_unique (hG n) ((hG m).mono hsub) fun s hs hre =>
      (hGψ n s hs hre).trans (hGψ m s (hsub hs) hre).symm
  have hmem : ∀ s : ℂ, s ∈ ball (0 : ℂ) ((⌈‖s‖⌉₊ : ℝ) + 1) := fun s => by
    rw [mem_ball_zero_iff]; linarith [Nat.le_ceil ‖s‖]
  have hΦ : ∀ (n : ℕ), ∀ s ∈ ball (0 : ℂ) ((n : ℝ) + 1), G ⌈‖s‖⌉₊ s = G n s := fun n s hs => by
    rcases le_total ⌈‖s‖⌉₊ n with h1 | h1
    · exact hcoh _ _ h1 (hmem s)
    · exact (hcoh _ _ h1 hs).symm
  refine ⟨fun s => G ⌈‖s‖⌉₊ s, fun s => ?_, fun s hs => hGψ _ s (hmem s) hs⟩
  have hnb := isOpen_ball.mem_nhds (hmem s)
  refine ((hG _).differentiableAt hnb).congr_of_eventuallyEq ?_
  filter_upwards [hnb] with t ht using hΦ _ t ht

omit h in
/-- Entire functions that agree on the right half-plane are equal. -/
lemma entire_unique {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hFG : ∀ s : ℂ, 0 < s.re → F s = G s) (s : ℂ) : F s = G s := by
  have h1 := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := F) (g := G) (z₀ := 1)
    (fun z _ => hF.analyticAt z) (fun z _ => hG.analyticAt z) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < (1 : ℂ).re by simp)] with s hs using hFG s hs)
  rw [h1]

/-- The continuation to the punctured plane. -/
lemma Boett.exists_punctured {τ η : ℝ} {E : ℂ → ℂ} (hη : 0 < η)
    (hE : DifferentiableOn ℂ E (ball (τ * Complex.I) η))
    (hEψ : ∀ s ∈ ball (τ * Complex.I) η, 0 < s.re → E s = ψ (Complex.exp s)) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {0}ᶜ ∧ (∀ w : ℂ, 1 < ‖w‖ → Ψ w = ψ w) ∧
      ∀ w : ℂ, w ≠ 0 → P.eval (Ψ w) = Ψ (w ^ d) := by
  obtain ⟨Φ, hΦ, hΦψ⟩ := h.exists_entire hη hE hEψ
  have hper : ∀ (m : ℤ) (s : ℂ), Φ (s + m * (2 * Real.pi * Complex.I)) = Φ s := fun m =>
    entire_unique (hΦ.comp (by fun_prop : Differentiable ℂ fun s : ℂ =>
      s + m * (2 * Real.pi * Complex.I))) hΦ fun s hs => by
        rw [hΦψ _ (by simpa using hs), hΦψ s hs, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
          mul_one]
  have hexp : ∀ s t : ℂ, Complex.exp s = Complex.exp t → Φ s = Φ t := fun s t hst => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
    rw [hm, hper]
  have hd0 : (d : ℝ) > 0 := by have := h.two; exact_mod_cast (by omega : 0 < d)
  have hfe : ∀ s : ℂ, P.eval (Φ s) = Φ (d * s) :=
    entire_unique (P.differentiable.comp hΦ) (hΦ.comp (by fun_prop : Differentiable ℂ fun s : ℂ =>
      (d : ℂ) * s)) fun s hs => by
        have h1 : 0 < ((d : ℂ) * s).re := by
          have : ((d : ℂ) * s).re = d * s.re := by simp
          rw [this]; exact mul_pos hd0 hs
        rw [hΦψ s hs, hΦψ _ h1, h.eq _ (by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hs),
          ← Complex.exp_nat_mul]
  refine ⟨fun w => Φ (Complex.log w), fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hw0 : w ≠ 0 := hw
    have h1 : DifferentiableAt ℂ (fun v : ℂ => Φ (Complex.log w + Complex.log (v / w))) w := by
      refine DifferentiableAt.comp w (hΦ _) ((differentiableAt_const _).add ?_)
      refine DifferentiableAt.clog (by fun_prop) ?_
      rw [div_self hw0]; exact Complex.one_mem_slitPlane
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
    have hv0 : v ≠ 0 := hv
    refine hexp _ _ ?_
    rw [Complex.exp_add, Complex.exp_log hv0, Complex.exp_log hw0,
      Complex.exp_log (div_ne_zero hv0 hw0)]
    field_simp
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    try simp only
    rw [hΦψ _ (by rw [Complex.log_re]; exact Real.log_pos hw), Complex.exp_log hw0]
  · try simp only
    rw [hfe]
    refine hexp _ _ ?_
    rw [Complex.exp_nat_mul, Complex.exp_log hw, Complex.exp_log (pow_ne_zero _ hw)]

end Entire

/-- Size of a polynomial. -/
lemma poly_size (P : ℂ[X]) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ z : ℂ, max 1 ‖P.eval z‖ ≤ A * max 1 ‖z‖ ^ P.natDegree := by
  refine ⟨1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, ?_, fun z => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have h1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
    have hS : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 1 ≤ max 1 ‖z‖ ^ P.natDegree := one_le_pow₀ h1
    refine max_le (by nlinarith) ?_
    rw [eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * max 1 ‖z‖ ^ P.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have := Finset.mem_range.1 hi
          exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
            (pow_le_pow_right₀ h1 (by omega))
      _ = (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * max 1 ‖z‖ ^ P.natDegree := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The continuation has at most a pole at `0`. -/
lemma pole_bound {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {Ψ : ℂ → ℂ} (hΨ : DifferentiableOn ℂ Ψ {0}ᶜ)
    (hf : ∀ w : ℂ, w ≠ 0 → P.eval (Ψ w) = Ψ (w ^ P.natDegree)) :
    ∃ m : ℕ, ∀ v : ℂ, v ≠ 0 → ‖v‖ < Real.exp (-1) → ‖v ^ m * Ψ v‖ ≤ 1 := by
  set d := P.natDegree with hdd
  obtain ⟨A, hA1, hA⟩ := poly_size P
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hcomp : IsCompact {v : ℂ | Real.exp (-d) ≤ ‖v‖ ∧ ‖v‖ ≤ Real.exp (-1)} := by
    refine (isCompact_closedBall (0 : ℂ) (Real.exp (-1))).of_isClosed_subset ?_ fun w hw => by
      simpa using hw.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨X, hX⟩ := hcomp.exists_bound_of_continuousOn (hΨ.continuousOn.mono fun v hv => by
    have h1 : 0 < ‖v‖ := (Real.exp_pos _).trans_le hv.1
    exact norm_pos_iff.1 h1)
  set Y := A * max 1 X with hY
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hA1 (le_max_left _ _)
  have hiter : ∀ (k : ℕ) (z : ℂ), ‖z‖ ≤ X →
      A * max 1 ‖(fun x => P.eval x)^[k] z‖ ≤ Y ^ d ^ k := by
    intro k z hz
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id, pow_zero, pow_one]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hz) (by linarith)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set y := (fun x => P.eval x)^[k] z
      have h1 : 1 ≤ max 1 ‖y‖ := le_max_left _ _
      calc A * max 1 ‖P.eval y‖ ≤ A * (A * max 1 ‖y‖ ^ d) :=
            mul_le_mul_of_nonneg_left (hA y) (by linarith)
        _ = A ^ 2 * max 1 ‖y‖ ^ d := by ring
        _ ≤ A ^ d * max 1 ‖y‖ ^ d :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 hd) (by positivity)
        _ = (A * max 1 ‖y‖) ^ d := by rw [mul_pow]
        _ ≤ (Y ^ d ^ k) ^ d := pow_le_pow_left₀ (by positivity) ih d
        _ = Y ^ d ^ (k + 1) := by rw [← pow_mul, pow_succ]
  have hfit : ∀ (k : ℕ) (u : ℂ), u ≠ 0 → (fun x => P.eval x)^[k] (Ψ u) = Ψ (u ^ d ^ k) := by
    intro k u hu
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hf _ (pow_ne_zero _ hu), ← pow_mul, pow_succ]
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.log Y)
  refine ⟨m, fun v hv hv1 => ?_⟩
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set a := -Real.log ‖v‖ with ha
  have ha1 : 1 < a := by
    have := Real.log_lt_log hvn hv1
    rw [Real.log_exp] at this; linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ha1.le hd1
  have hN : (0 : ℝ) < (d : ℝ) ^ k := by positivity
  have hNc : ((d ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by omega : 0 < d) k).ne'
  set u := Complex.exp (Complex.log v / (d ^ k : ℕ)) with hu
  have huv : u ^ d ^ k = v := by
    rw [hu, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hNc, Complex.exp_log hv]
  have hun : ‖u‖ = Real.exp (-(a / (d : ℝ) ^ k)) := by
    rw [hu, Complex.norm_exp, Complex.div_natCast_re, Complex.log_re, Nat.cast_pow]
    congr 1; rw [ha]; ring
  have hu1 : 1 ≤ a / (d : ℝ) ^ k := (one_le_div hN).2 hk1
  have hu2 : a / (d : ℝ) ^ k ≤ d := by
    rw [div_le_iff₀ hN, ← pow_succ']; exact hk2.le
  have hub := hX u ⟨by rw [hun]; exact Real.exp_le_exp.2 (by linarith),
    by rw [hun]; exact Real.exp_le_exp.2 (by linarith)⟩
  have h1 := hiter k (Ψ u) hub
  rw [hfit k u (Complex.exp_ne_zero _), huv] at h1
  have h2 : ‖Ψ v‖ ≤ Y ^ d ^ k := by
    refine le_trans ?_ h1
    calc ‖Ψ v‖ ≤ 1 * max 1 ‖Ψ v‖ := by rw [one_mul]; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hA1 (by positivity)
  have h3 : Y ^ d ^ k ≤ Real.exp (m * a) := by
    have hY0 : 0 < Y := by linarith
    have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Nat.cast_pow, mul_comm]
    exact mul_le_mul hm hk1 hN.le (hlY.trans hm)
  have h4 : ‖v‖ = Real.exp (-a) := by rw [ha, neg_neg, Real.exp_log hvn]
  rw [norm_mul, norm_pow, h4, ← Real.exp_nat_mul]
  calc Real.exp (m * -a) * ‖Ψ v‖ ≤ Real.exp (m * -a) * Real.exp (m * a) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- **Rigidity.** If monic polynomials have sup norms on the Julia set arbitrarily close to `1`,
then the Julia set is the unit circle. -/
theorem rigid {P : ℂ[X]} {ψ : ℂ → ℂ} (h : Boett P P.natDegree ψ) (hne : (filled P).Nonempty)
    (hyp : Disjoint (closure (postcrit P)) (julia P)) (hs : NearOne P)
    (hcr : ∃ c ∈ filled P, c ∉ julia P) : julia P = sphere 0 1 := by
  classical
  obtain ⟨τ, η, E, hη, hE, hEψ⟩ := across h hne hyp hs
  obtain ⟨Ψ, hΨ, hΨψ, hf⟩ := h.exists_punctured hη hE hEψ
  have hΨd : ∀ v : ℂ, v ≠ 0 → DifferentiableAt ℂ Ψ v := fun v hv =>
    hΨ.differentiableAt (isOpen_compl_singleton.mem_nhds hv)
  -- removable singularity after multiplication by a power
  have hex : ∃ m : ℕ, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ v : ℂ, v ≠ 0 → F v = v ^ m * Ψ v := by
    obtain ⟨m, hm⟩ := pole_bound h.two hΨ hf
    set f : ℂ → ℂ := fun v => v ^ m * Ψ v with hfd
    have hfda : ∀ v : ℂ, v ≠ 0 → DifferentiableAt ℂ f v := fun v hv =>
      (differentiableAt_pow m).mul (hΨd v hv)
    have hb : ball (0 : ℂ) (Real.exp (-1)) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (Real.exp_pos _)
    have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove (f := f) hb
      (fun v hv => (hfda v hv.2).differentiableWithinAt)
      ⟨1, by
        rintro _ ⟨v, hv, rfl⟩
        exact hm v hv.2 (by simpa using hv.1)⟩
    refine ⟨m, Function.update f 0 (limUnder (𝓝[≠] 0) f), fun v => ?_, fun v hv =>
      Function.update_of_ne hv _ _⟩
    by_cases hv : v = 0
    · rw [hv]; exact hrem.differentiableAt hb
    · refine (hfda v hv).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hv] with y hy using Function.update_of_ne hy _ _
  have hψΨ : ∀ᶠ v : ℂ in cobounded ℂ, Ψ v = ψ v ∧ 1 < ‖v‖ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with v hv
      using ⟨hΨψ v hv, hv⟩
  obtain ⟨F, hF, hFv⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hm0 | hmp
  · -- no pole: the exterior map is the identity
    have hid : ∀ v : ℂ, F v - v = 0 := by
      refine fun v => (hF.sub differentiable_id).apply_eq_of_tendsto_cocompact v ?_
      rw [← cobounded_eq_cocompact]
      refine h.lim.congr' ?_
      filter_upwards [hψΨ] with v hv
      have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith [hv.2])
      simp only [Pi.sub_apply, id]
      rw [hFv v hv0, hm0, pow_zero, one_mul, hv.1]
    have hψid : ∀ w : ℂ, 1 < ‖w‖ → ψ w = w := fun w hw => by
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      have h1 := hFv w hw0
      rw [hm0, pow_zero, one_mul, hΨψ w hw] at h1
      rw [← h1]; exact sub_eq_zero.1 (hid w)
    have hK : (filled P)ᶜ = (closedBall (0 : ℂ) 1)ᶜ := by
      rw [h.compl_filled]
      ext z
      simp only [mem_image, mem_ofPred_eq, mem_compl_iff, mem_closedBall_zero_iff, not_le]
      constructor
      · rintro ⟨w, hw, rfl⟩; rwa [hψid w hw]
      · intro hz; exact ⟨z, hz, hψid z hz⟩
    rw [julia, compl_injective hK, frontier_closedBall _ one_ne_zero]
  · -- a pole: every point is a value
    exfalso
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hm] at hFv
    have hF0 : F 0 ≠ 0 := by
      intro h0
      refine Nat.find_min hex (m := m) (by omega) ⟨dslope F 0, ?_, fun v hv => ?_⟩
      · rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope univ_mem).2 hF.differentiableOn
      · have h1 := sub_smul_dslope F 0 v
        rw [sub_zero, h0, sub_zero, smul_eq_mul, hFv v hv, pow_succ] at h1
        refine mul_left_cancel₀ hv ?_
        rw [h1]; ring
    obtain ⟨c, hcK, hcJ⟩ := hcr
    obtain ⟨v, hv0, hvc⟩ : ∃ v : ℂ, v ≠ 0 ∧ Ψ v = c := by
      by_contra hcon
      push Not at hcon
      have hne0 : ∀ v : ℂ, F v - c * v ^ (m + 1) ≠ 0 := fun v => by
        by_cases hv : v = 0
        · rw [hv, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero]; exact hF0
        · rw [hFv v hv, show v ^ (m + 1) * Ψ v - c * v ^ (m + 1) = v ^ (m + 1) * (Ψ v - c) by ring]
          exact mul_ne_zero (pow_ne_zero _ hv) (sub_ne_zero.2 (hcon v hv))
      have hdi : Differentiable ℂ fun v => (F v - c * v ^ (m + 1))⁻¹ :=
        (hF.sub (by fun_prop)).inv hne0
      have hlim : Tendsto (fun v => (F v - c * v ^ (m + 1))⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← cobounded_eq_cocompact]
        refine tendsto_inv₀_cobounded.comp ?_
        rw [← tendsto_norm_atTop_iff_cobounded]
        obtain ⟨R, hR1, hR⟩ := exists_near h.lim
        refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(1 + ‖c‖))
          (tendsto_norm_cobounded_atTop (E := ℂ)))
        filter_upwards [hψΨ, tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R (2 + ‖c‖))]
          with v hv hvR
        have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith [hv.2])
        have h1 := hR v ((le_max_left _ _).trans hvR)
        have h2 : ‖v‖ - (1 + ‖c‖) ≤ ‖Ψ v - c‖ := by
          rw [hv.1]
          have h3 : ‖v‖ ≤ ‖ψ v - c‖ + ‖ψ v - v‖ + ‖c‖ := by
            calc ‖v‖ = ‖(ψ v - c) - (ψ v - v) + c‖ := by congr 1; ring
              _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          linarith
        have h4 : 1 ≤ ‖v‖ ^ (m + 1) := one_le_pow₀ hv.2.le
        have h5 := (le_max_right R (2 + ‖c‖)).trans hvR
        rw [hFv v hv0, show v ^ (m + 1) * Ψ v - c * v ^ (m + 1) = v ^ (m + 1) * (Ψ v - c) by ring,
          norm_mul, norm_pow]
        nlinarith
      have h0 := hdi.apply_eq_of_tendsto_cocompact 0 hlim
      exact hne0 0 (inv_eq_zero.1 h0)
    rcases lt_trichotomy ‖v‖ 1 with hv1 | hv1 | hv1
    · -- inside: the orbit of `c` would escape
      obtain ⟨C, hC⟩ := mem_filled_iff.1 hcK
      have hd1 : 1 < P.natDegree := h.two
      have hfit : ∀ k : ℕ, (fun x => P.eval x)^[k] c = Ψ (v ^ P.natDegree ^ k) := fun k => by
        induction k with
        | zero => simp [hvc]
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, hf _ (pow_ne_zero _ hv0), ← pow_mul, pow_succ]
      have ht : Tendsto (fun k : ℕ => v ^ P.natDegree ^ k) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv1).comp
          (_root_.tendsto_pow_atTop_atTop_of_one_lt hd1)
      have h1 : Tendsto (fun k : ℕ => F (v ^ P.natDegree ^ k)) atTop (𝓝 (F 0)) :=
        (hF.continuous.tendsto 0).comp ht
      have h2 : Tendsto (fun k : ℕ => F (v ^ P.natDegree ^ k)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun k : ℕ => ‖(v ^ P.natDegree ^ k) ^ (m + 1)‖ * C) atTop (𝓝 0) := by
          have := ((ht.pow (m + 1)).norm).mul_const C
          simpa using this
        refine squeeze_zero_norm (fun k => ?_) h3
        rw [hFv _ (pow_ne_zero _ hv0), norm_mul, ← hfit]
        exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
      exact hF0 (tendsto_nhds_unique h1 h2)
    · -- on the circle: `c` is a boundary point
      refine hcJ ⟨subset_closure hcK, fun hint => ?_⟩
      have hct : Tendsto (fun t : ℝ => Ψ (t * v)) (𝓝[>] 1) (𝓝 c) := by
        have h1 : ContinuousAt (fun t : ℝ => Ψ (t * v)) 1 := by
          refine ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * v) (g := Ψ) ?_ (by fun_prop)
          simpa using (hΨd v hv0).continuousAt
        have h2 := h1.tendsto
        simp only [Complex.ofReal_one, one_mul, hvc] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht1, ht2⟩ := ((hct.eventually_mem (isOpen_interior.mem_nhds hint)).and
        self_mem_nhdsWithin).exists
      have ht0 : (1 : ℝ) < t := ht2
      have htv : 1 < ‖(t : ℂ) * v‖ := by
        rw [norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact ht0
      have h3 : Ψ (t * v) ∈ filled P := interior_subset ht1
      rw [hΨψ _ htv] at h3
      exact h.not_mem htv h3
    · rw [hΨψ v hv1] at hvc
      exact h.not_mem hv1 (hvc ▸ hcK)

end WidomJulia

#print axioms WidomJulia.rigid
