import RUBIN55.Laurent

/-! Last step, part 1: the pairing of `T(ψ(w))` with the derivative of `F(ψ(w))`. Everything is
written in `z = 1/w`, first on `|z| = s < 1`, then on the unit circle by continuity. -/

open Set Filter Topology Metric

namespace RUBIN55

lemma mean_deriv {g g' : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ sphere (0 : ℂ) s, HasDerivAt g (g' z) z) :
    Real.circleAverage (fun z => z * g' z) 0 s = 0 := by
  have h1 : (∮ z in C(0, s), g' z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hs.le
      fun z hz => (h z hz).hasDerivWithinAt
  have h2 : (∮ z in C(0, s), g' z)
      = Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 s θ * g' (circleMap 0 s θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, smul_eq_mul]; ring
  rw [h2] at h1
  rw [Real.circleAverage, (mul_eq_zero.1 h1).resolve_left Complex.I_ne_zero, smul_zero]

lemma poly_prim (P : Polynomial ℂ) : ∃ Q : Polynomial ℂ, Polynomial.derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, Polynomial.derivative_add⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n : ℂ) + 1)), ?_⟩
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Polynomial.derivative_monomial]
    congr 1
    push_cast
    field_simp

/-- A power series that converges on the punctured disc is differentiable on the disc. -/
lemma series_diff {b : ℕ → ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → Summable fun k => b k * z ^ k) :
    DifferentiableOn ℂ (fun z => ∑' k, b k * z ^ k) (ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  obtain ⟨a, h1, h2⟩ := exists_between hz1
  have ha : 0 < a := (norm_nonneg z).trans_lt h1
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hs := (h a (by exact_mod_cast ha.ne') (by rwa [hn])).norm
  have key := Complex.differentiableOn_tsum_of_summable_norm (F := fun k z => b k * z ^ k)
    (U := ball (0 : ℂ) a) hs (fun k => by fun_prop) isOpen_ball fun k w hw => by
      have hw1 : ‖w‖ ≤ a := by simpa using (mem_ball_zero_iff.1 hw).le
      simp only [norm_mul, norm_pow, hn]
      gcongr
  exact (key.differentiableAt (isOpen_ball.mem_nhds (by simpa using h1))).differentiableWithinAt

/-- The test function: `z^(q+1) + e (m z^{-m} - ∑_{k<q} (k+1) B_k z^(k+1))`. -/
noncomputable def V (q m : ℕ) (B : ℕ → ℂ) (e z : ℂ) : ℂ :=
  z ^ (q + 1) + e * (m * z⁻¹ ^ m - ∑ k ∈ Finset.range q, ((k : ℂ) + 1) * B k * z ^ (k + 1))

/-- `z^n T(ψ(1/z))`, extended to `z = 0`. -/
noncomputable def NN (ψ : ℂ → ℂ) (T : Polynomial ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (T.natDegree + 1), T.coeff i * z ^ (T.natDegree - i) * HH ψ z ^ i

lemma NN_zero (ψ : ℂ → ℂ) {T : Polynomial ℂ} (hT : T.Monic) : NN ψ T 0 = 1 := by
  rw [NN, Finset.sum_range_succ, Finset.sum_eq_zero]
  · have h1 : T.coeff T.natDegree = 1 := hT
    simp [HH, h1]
  · intro i hi
    have : T.natDegree - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [this]

lemma NN_eq (ψ : ℂ → ℂ) (T : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    NN ψ T z = z ^ T.natDegree * T.eval (ψ z⁻¹) := by
  rw [NN, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ T.natDegree := by have := Finset.mem_range.1 hi; omega
  have e : z ^ T.natDegree = z ^ (T.natDegree - i) * z ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  simp only [HH, hz, ite_false, mul_pow]
  rw [e]; ring

section
variable {K : ℝ} {ψ : ℂ → ℂ} {T F : Polynomial ℂ} {q m : ℕ} {B : ℕ → ℂ}

lemma pairing_in (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hT : T.Monic) (hq : T.natDegree = q + 1)
    (hB : ∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ w) - w ^ m))
    (e : ℂ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.circleAverage (fun z => T.eval (ψ z⁻¹) * V q m B e z) 0 s
      = 1 + e * (((q : ℂ) + 1) * B q) := by
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  let S : ℂ → ℂ := fun z => ∑' k, B (q + k) * z ^ k
  -- the expansion, with the tail as `z^(q+1) S(z)`
  have htail : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → HasSum (fun k => B (q + k) * z ^ k)
      ((z ^ (q + 1))⁻¹ * (F.eval (ψ z⁻¹) - z⁻¹ ^ m - ∑ k ∈ Finset.range q, B k * z ^ (k + 1))) := by
    intro z hz h1
    have h2 := hB _ (one_lt_inv_norm hz h1)
    simp only [inv_inv] at h2
    refine (((hasSum_nat_add_iff' q).2 h2).mul_left (z ^ (q + 1))⁻¹).congr_fun fun k => ?_
    have : z ^ (k + q + 1) = z ^ (q + 1) * z ^ k := by ring
    rw [this, add_comm k q]
    field_simp
  have hSd : DifferentiableOn ℂ S (ball 0 1) := series_diff fun z hz h1 => (htail z hz h1).summable
  have hFS : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → F.eval (ψ z⁻¹)
      = z⁻¹ ^ m + ∑ k ∈ Finset.range q, B k * z ^ (k + 1) + z ^ (q + 1) * S z := by
    intro z hz h1
    have h3 : S z = _ := (htail z hz h1).tsum_eq
    rw [h3]; field_simp; ring
  have hS0 : S 0 = B q := by
    have : S 0 = B (q + 0) * 0 ^ 0 := tsum_eq_single 0 fun k hk => by simp [hk]
    simpa using this
  let L : ℂ → ℂ := fun z => ((q : ℂ) + 1) * S z + z * deriv S z
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    (hSd.const_mul _).add (differentiableOn_id.mul (hSd.deriv isOpen_ball))
  -- the derivative of `F(ψ(1/z))`
  have hphi : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → DifferentiableAt ℂ (fun z => ψ z⁻¹) z := fun z hz h1 =>
    DifferentiableAt.comp z (hd.differentiableAt (hopen.mem_nhds (one_lt_inv_norm hz h1)))
      (differentiableAt_inv hz)
  let G : ℂ → ℂ := fun z => (Polynomial.derivative F).eval (ψ z⁻¹) * deriv (fun z => ψ z⁻¹) z
  have hG : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → z * G z = -(m * z⁻¹ ^ m)
      + ∑ k ∈ Finset.range q, ((k : ℂ) + 1) * B k * z ^ (k + 1) + z ^ (q + 1) * L z := by
    intro z hz h1
    have d1 : HasDerivAt (fun z => F.eval (ψ z⁻¹)) (G z) z :=
      HasDerivAt.comp (h₂ := fun y => F.eval y) z (F.hasDerivAt (ψ z⁻¹)) (hphi z hz h1).hasDerivAt
    have dS : HasDerivAt S (deriv S z) z :=
      (hSd.differentiableAt (isOpen_ball.mem_nhds (by simpa using h1))).hasDerivAt
    have d2 := (((hasDerivAt_inv hz).fun_pow m).add
      (HasDerivAt.fun_sum (u := Finset.range q)
        fun k _ => (hasDerivAt_pow (k + 1) z).const_mul (B k))).add
      ((hasDerivAt_pow (q + 1) z).mul dS)
    have hev : (fun z => F.eval (ψ z⁻¹)) =ᶠ[𝓝 z] fun z =>
        z⁻¹ ^ m + ∑ k ∈ Finset.range q, B k * z ^ (k + 1) + z ^ (q + 1) * S z := by
      filter_upwards [isOpen_ne.mem_nhds hz, isOpen_ball.mem_nhds
        (show z ∈ ball (0 : ℂ) 1 by simpa using h1)] with y hy hy1
      exact hFS y hy (by simpa using hy1)
    have h3 := d1.unique (d2.congr_of_eventuallyEq hev)
    rw [h3, mul_add, mul_add, Finset.mul_sum]
    have t1 : z * (m * z⁻¹ ^ (m - 1) * -(z ^ 2)⁻¹) = -(m * z⁻¹ ^ m) := by
      cases m with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, pow_succ]; field_simp
    have t2 : ∀ k ∈ Finset.range q, z * (B k * (((k + 1 : ℕ) : ℂ) * z ^ (k + 1 - 1)))
        = ((k : ℂ) + 1) * B k * z ^ (k + 1) := fun k _ => by
      simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [t1, Finset.sum_congr rfl t2]
    simp only [L, Nat.add_sub_cancel]; push_cast; ring
  -- the two means
  have hsph : ∀ z ∈ sphere (0 : ℂ) s, z ≠ 0 ∧ ‖z‖ < 1 := fun z hz => by
    have : ‖z‖ = s := by simpa using hz
    exact ⟨norm_pos_iff.1 (by linarith), by linarith⟩
  have hNd : DifferentiableOn ℂ (NN ψ T) (ball 0 1) := by
    unfold NN
    exact DifferentiableOn.fun_sum fun i _ =>
      ((differentiableOn_id.pow _).const_mul _).mul ((HH_diff hb hd).pow _)
  have hMd : DifferentiableOn ℂ (fun z => NN ψ T z * (1 + e * L z)) (ball 0 1) :=
    hNd.mul ((hLd.const_mul e).const_add 1)
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have m1 : Real.circleAverage (fun z => NN ψ T z * (1 + e * L z)) 0 s
      = 1 + e * (((q : ℂ) + 1) * B q) := by
    have h := circleAverage_of_differentiable_on_off_countable (c := (0 : ℂ)) (R := s)
      (f := fun z => NN ψ T z * (1 + e * L z)) countable_empty
      (by rw [abs_of_pos hs0]; exact hMd.continuousOn.mono hsub)
      (by
        rw [abs_of_pos hs0]
        exact fun z hz => hMd.differentiableAt
          (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1))))
    rw [h, NN_zero ψ hT]; simp [L, hS0]
  obtain ⟨Q, hQ⟩ := poly_prim (T * Polynomial.derivative F)
  have m2 : Real.circleAverage (fun z => z * (-e * (T.eval (ψ z⁻¹) * G z))) 0 s = 0 := by
    refine mean_deriv (g := fun z => -e * Q.eval (ψ z⁻¹)) hs0 fun z hz => ?_
    have h := ((Q.hasDerivAt (ψ z⁻¹)).comp z
      (hphi z (hsph z hz).1 (hsph z hz).2).hasDerivAt).const_mul (-e)
    refine h.congr_deriv ?_
    rw [hQ, Polynomial.eval_mul]; simp only [G]; ring
  have hEq : ∀ z ∈ sphere (0 : ℂ) s, z * (-e * (T.eval (ψ z⁻¹) * G z))
      = T.eval (ψ z⁻¹) * V q m B e z - NN ψ T z * (1 + e * L z) := fun z hz => by
    have h := hG z (hsph z hz).1 (hsph z hz).2
    rw [NN_eq ψ T (hsph z hz).1, hq]
    simp only [V]
    linear_combination (-e * T.eval (ψ z⁻¹)) * h
  have c0 : ContinuousOn (fun z : ℂ => ψ z⁻¹) (sphere 0 s) := fun z hz =>
    (hphi z (hsph z hz).1 (hsph z hz).2).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 s) :=
    continuousOn_inv₀.mono fun z hz => (hsph z hz).1
  have c1 : ContinuousOn (fun z => T.eval (ψ z⁻¹) * V q m B e z) (sphere 0 s) := by
    refine (T.continuous.comp_continuousOn c0).mul ?_
    unfold V
    fun_prop
  have c2 : ContinuousOn (fun z => NN ψ T z * (1 + e * L z)) (sphere 0 s) :=
    hMd.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hsum := Real.circleAverage_fun_sub (c1.circleIntegrable hs0.le) (c2.circleIntegrable hs0.le)
  rw [← Real.circleAverage_congr_sphere (f₁ := fun z => z * (-e * (T.eval (ψ z⁻¹) * G z)))
    (by rw [abs_of_pos hs0]; exact hEq), m2, m1] at hsum
  exact (sub_eq_zero.1 hsum.symm)

/-- The same on the unit circle, by continuity. -/
lemma pairing_circle (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hc : ContinuousOn ψ {w | 1 ≤ ‖w‖})
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hT : T.Monic) (hq : T.natDegree = q + 1)
    (hB : ∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ w) - w ^ m))
    (e : ℂ) :
    Real.circleAverage (fun z => T.eval (ψ z⁻¹) * V q m B e z) 0 1
      = 1 + e * (((q : ℂ) + 1) * B q) := by
  let D : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ ≤ 1}
  let f : ℂ → ℂ := fun z => T.eval (ψ z⁻¹) * V q m B e z
  let σ : ℝ → ℝ := fun t => (1 + |t|)⁻¹
  have hσ0 : ∀ t, 0 < σ t := fun t => by positivity
  have hσ1 : ∀ t, σ t ≤ 1 := fun t => inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
  have ci : ContinuousOn (fun z : ℂ => z⁻¹) D := continuousOn_inv₀.mono fun z hz => hz.1
  have hf : ContinuousOn f D := by
    refine (T.continuous.comp_continuousOn (hc.comp ci fun z hz => ?_)).mul ?_
    · show 1 ≤ ‖z⁻¹‖
      rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 hz.1)).2 hz.2
    · unfold V
      fun_prop
  have hσc : Continuous σ := by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    positivity
  have hfc : Continuous (Function.uncurry fun (t θ : ℝ) => f (circleMap 0 (σ t) θ)) := by
    refine hf.comp_continuous (f := fun p : ℝ × ℝ => circleMap 0 (σ p.1) p.2) ?_ fun p => ?_
    · simp only [circleMap]; fun_prop
    · have hn : ‖circleMap 0 (σ p.1) p.2‖ = σ p.1 := by
        rw [norm_circleMap_zero, abs_of_pos (hσ0 _)]
      exact ⟨norm_pos_iff.1 (by rw [hn]; exact hσ0 _), by rw [hn]; exact hσ1 _⟩
  have hJ : Continuous fun t => Real.circleAverage f 0 (σ t) := by
    unfold Real.circleAverage
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc 0
      (2 * Real.pi)).const_smul _
  have hE := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hJ
    (continuous_const (y := 1 + e * (((q : ℂ) + 1) * B q))) fun t ht => by
      have : 0 < |t| := abs_pos.2 ht
      exact pairing_in hb hd hT hq hB e (hσ0 t) (inv_lt_one_of_one_lt₀ (by linarith))
  have h0 := congrFun hE 0
  simpa [σ, f] using h0

end

end RUBIN55

#print axioms RUBIN55.pairing_circle
