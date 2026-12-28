import SYMB47.Defs
import SYMB47.Weight

/-! The coordinate change `x = w^{-(re-1)} (F - Y^e)`, and what it says about `S`. -/

open MvPolynomial

namespace SYMB47

universe u v
variable {k : Type u} [Field k] {r : ℕ}

theorem fin_cases' {motive : Fin (r + 2) → Prop} (h0 : motive 0)
    (hy : ∀ j : Fin r, motive j.succ.castSucc) (hw : motive (Fin.last (r + 1))) : ∀ i, motive i :=
  fun i => Fin.lastCases hw (fun i => Fin.cases h0 hy i) i

section maps
variable {K : Type v} [Field K] (ι : Polynomial k →+* K)

/-- Images of the variables under `Phi`. -/
noncomputable def phiVar (r e : ℕ) : Fin (r + 2) → MvPolynomial (Option (Fin r)) K :=
  Fin.snoc (Fin.cons (C ((ι Polynomial.X ^ (r * e - 1))⁻¹) * (X none - ∏ j, X (some j) ^ e))
    (fun j => X (some j))) (C (ι Polynomial.X))

/-- `S → K[F, y]`, sending `f` to `F`. -/
noncomputable def Phi (r e : ℕ) : Sr k r →+* MvPolynomial (Option (Fin r)) K :=
  eval₂Hom (C.comp (ι.comp Polynomial.C)) (phiVar ι r e)

theorem Phi_x (e : ℕ) : Phi ι r e (vx k r) =
    C ((ι Polynomial.X ^ (r * e - 1))⁻¹) * (X none - ∏ j, X (some j) ^ e) := by
  rw [Phi, vx, coe_eval₂Hom, eval₂_X, phiVar, ← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.cons_zero]

theorem Phi_y (e : ℕ) (j : Fin r) : Phi ι r e (vy k r j) = X (some j) := by
  rw [Phi, vy, coe_eval₂Hom, eval₂_X, phiVar, Fin.snoc_castSucc, Fin.cons_succ]

theorem Phi_w (e : ℕ) : Phi ι r e (vw k r) = C (ι Polynomial.X) := by
  rw [Phi, vw, coe_eval₂Hom, eval₂_X, phiVar, Fin.snoc_last]

theorem Phi_C (e : ℕ) (a : k) : Phi ι r e (C a) = C (ι (Polynomial.C a)) := by
  rw [Phi, coe_eval₂Hom, eval₂_C]; rfl

variable (hι : Function.Injective ι)
include hι

theorem iX_ne : ι Polynomial.X ≠ 0 := by
  rw [Ne, map_eq_zero_iff ι hι]; exact Polynomial.X_ne_zero

theorem Phi_f (e : ℕ) : Phi ι r e (f k r e) = X none := by
  have h : (ι Polynomial.X ^ (r * e - 1)) ≠ 0 := pow_ne_zero _ (iX_ne ι hι)
  rw [f, map_add, map_mul, map_pow, map_prod, Phi_x, Phi_w]
  simp only [map_pow, Phi_y]
  rw [mul_right_comm, ← C_pow, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul, sub_add_cancel]

theorem J_le (q e : ℕ) (hc : 0 < e * q) :
    J k r q e ≤ (W1 K r (e * q) 1).comap (Phi ι r e) := by
  rw [J, Ideal.span_le]
  rintro _ (rfl | ⟨j, rfl⟩)
  · change Phi ι r e (f k r e) ∈ W1 K r (e * q) 1
    rw [Phi_f ι hι]
    exact monomial_mem_W _ (by simp [wt1])
  · change Phi ι r e (vy k r j ^ (e * q)) ∈ W1 K r (e * q) 1
    rw [map_pow, Phi_y, X_pow_eq_monomial]
    refine monomial_mem_W _ ?_
    rw [wt1]
    have : 1 ≤ (Finsupp.single (some j) (e * q) : Option (Fin r) →₀ ℕ) (some j) / (e * q) := by
      rw [Finsupp.single_eq_same, Nat.div_self hc]
    refine this.trans (le_trans ?_ (Nat.le_add_left _ _))
    exact Finset.single_le_sum
      (f := fun j' => (Finsupp.single (some j) (e * q) : Option (Fin r) →₀ ℕ) (some j') / (e * q))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Elements outside `P` get a nonzero constant term. -/
theorem Phi_const (e : ℕ) (hr : 0 < r) (he : 0 < e) {s : Sr k r} (hs : s ∉ P k r) :
    (Phi ι r e s).coeff 0 ≠ 0 := by
  have h : (constantCoeff.comp (Phi ι r e)) =
      ι.comp (aeval (Fin.snoc (fun _ => 0) Polynomial.X) : Sr k r →ₐ[k] Polynomial k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Phi_C, Polynomial.algebraMap_eq]
    · refine fin_cases' ?_ ?_ ?_
      · have h1 := Phi_x (k := k) (r := r) ι e
        rw [vx] at h1
        have h2 : (aeval (Fin.snoc (fun _ => 0) Polynomial.X) : Sr k r →ₐ[k] Polynomial k) (X 0)
            = 0 := by rw [aeval_X, ← Fin.castSucc_zero, Fin.snoc_castSucc]
        change constantCoeff (Phi ι r e (X 0)) = ι ((aeval _ : Sr k r →ₐ[k] Polynomial k) (X 0))
        rw [h1, h2, map_zero]
        have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
        simp [he.ne', hr.ne']
      · intro j
        have h1 := Phi_y (k := k) ι e j
        rw [vy] at h1
        change constantCoeff (Phi ι r e (X _)) = ι ((aeval _ : Sr k r →ₐ[k] Polynomial k) (X _))
        rw [h1, aeval_X, Fin.snoc_castSucc, map_zero, constantCoeff_X]
      · have h1 := Phi_w (k := k) (r := r) ι e
        rw [vw] at h1
        change constantCoeff (Phi ι r e (X _)) = ι ((aeval _ : Sr k r →ₐ[k] Polynomial k) (X _))
        rw [h1, aeval_X, Fin.snoc_last, constantCoeff_C]
  have h2 := RingHom.congr_fun h s
  change (Phi ι r e s).coeff 0 = ι ((aeval _ : Sr k r →ₐ[k] Polynomial k) s) at h2
  rw [h2, Ne, map_eq_zero_iff ι hι]
  intro h3
  rw [P_eq_ker] at hs
  exact hs h3

omit hι

/-- `Phi` followed by `F = 0`. -/
noncomputable def Psi (r e : ℕ) : Sr k r →+* MvPolynomial (Fin r) K :=
  (theta K r).toRingHom.comp (Phi ι r e)

theorem Psi_apply (e : ℕ) (s : Sr k r) : Psi ι r e s = theta K r (Phi ι r e s) := rfl

theorem Psi_x (e : ℕ) : Psi ι r e (vx k r) =
    C (-(ι Polynomial.X ^ (r * e - 1))⁻¹) * ∏ j, X j ^ e := by
  rw [Psi_apply, Phi_x]
  simp only [theta, map_mul, map_sub, aeval_X, map_prod, map_pow, Option.elim, algHom_C,
    algebraMap_eq, map_neg]
  ring

theorem Psi_y (e : ℕ) (j : Fin r) : Psi ι r e (vy k r j) = X j := by
  rw [Psi_apply, Phi_y, theta, aeval_X]; rfl

theorem Psi_w (e : ℕ) : Psi ι r e (vw k r) = C (ι Polynomial.X) := by
  rw [Psi_apply, Phi_w, theta, algHom_C]; rfl

theorem Psi_C (e : ℕ) (a : k) : Psi ι r e (C a) = C (ι (Polynomial.C a)) := by
  rw [Psi_apply, Phi_C, theta, algHom_C]; rfl

include hι in
theorem Psi_f (e : ℕ) : Psi ι r e (f k r e) = 0 := by
  rw [Psi_apply, Phi_f ι hι, theta, aeval_X]; rfl

/-- Every monomial of `Psi G` comes from a monomial `x^i y^a w^c` of `G`: it is `y^(a + ei)`. -/
theorem Psi_support (e : ℕ) (G : Sr k r) (μ : Fin r →₀ ℕ) (h : (Psi ι r e G).coeff μ ≠ 0) :
    ∃ m ∈ G.support, ∀ j : Fin r, μ j = m j.succ.castSucc + e * m 0 := by
  classical
  rw [← support_sum_monomial_coeff G, map_sum, coeff_sum] at h
  obtain ⟨m, hm, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨m, hm, ?_⟩
  have key : ∃ c : K, Psi ι r e (monomial m (G.coeff m)) =
      C c * ∏ j : Fin r, X j ^ (m j.succ.castSucc + e * m 0) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_castSucc,
      Fin.prod_univ_succ]
    have hx := Psi_x (k := k) (r := r) ι e
    have hy := Psi_y (k := k) (r := r) ι e
    have hw := Psi_w (k := k) (r := r) ι e
    simp only [vx, vy, vw] at hx hy hw
    simp only [map_mul, map_pow, map_prod, Psi_C, Fin.castSucc_zero, hx, hy, hw]
    refine ⟨ι (Polynomial.C (G.coeff m)) * (-(ι Polynomial.X ^ (r * e - 1))⁻¹) ^ m 0 *
      ι Polynomial.X ^ m (Fin.last (r + 1)), ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_mul, Finset.prod_pow, C_mul, C_pow]
    ring
  obtain ⟨c, hc⟩ := key
  rw [hc, coeff_C_mul, prod_X_pow, coeff_monomial] at h0
  intro j
  split_ifs at h0 with h1
  · rw [← h1]; rfl
  · simp at h0

end maps

/-- `k[w][y] → S`. -/
noncomputable def lam (k : Type u) [Field k] (r : ℕ) : MvPolynomial (Fin r) (Polynomial k) →+* Sr k r :=
  eval₂Hom (Polynomial.aeval (vw k r)).toRingHom (vy k r)

theorem lam_C (a : Polynomial k) : lam k r (C a) = Polynomial.aeval (vw k r) a := by
  rw [lam, coe_eval₂Hom, eval₂_C]; rfl

theorem lam_X (j : Fin r) : lam k r (X j) = vy k r j := by
  rw [lam, coe_eval₂Hom, eval₂_X]

theorem Psi_lam {K : Type v} [Field K] (ι : Polynomial k →+* K) (e : ℕ)
    (H : MvPolynomial (Fin r) (Polynomial k)) : Psi ι r e (lam k r H) = map ι H := by
  have : (Psi ι r e).comp (lam k r) = map ι := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lam_C, map_C]
      have : ((Psi ι r e).comp (Polynomial.aeval (vw k r)).toRingHom) = C.comp ι := by
        apply Polynomial.ringHom_ext
        · intro b
          change Psi ι r e (Polynomial.aeval (vw k r) (Polynomial.C b)) = _
          rw [Polynomial.aeval_C, algebraMap_eq, Psi_C]; rfl
        · change Psi ι r e (Polynomial.aeval (vw k r) Polynomial.X) = _
          rw [Polynomial.aeval_X, Psi_w]; rfl
      exact RingHom.congr_fun this a
    · intro j
      rw [RingHom.comp_apply, lam_X, Psi_y, map_X]
  exact RingHom.congr_fun this H

/-- Modulo `f`, a power of `w` clears `x`. -/
theorem clear_x (e : ℕ) (G : Sr k r) : ∃ (M : ℕ) (H : MvPolynomial (Fin r) (Polynomial k)),
    f k r e ∣ vw k r ^ M * G - lam k r H := by
  have lw : lam k r (C Polynomial.X) = vw k r := by rw [lam_C, Polynomial.aeval_X]
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C (Polynomial.C a), ?_⟩
    rw [lam_C, Polynomial.aeval_C, algebraMap_eq, pow_zero, one_mul, sub_self]
    exact dvd_zero _
  | add G₁ G₂ h₁ h₂ =>
    obtain ⟨M₁, H₁, c₁, h₁⟩ := h₁
    obtain ⟨M₂, H₂, c₂, h₂⟩ := h₂
    refine ⟨M₁ + M₂, C Polynomial.X ^ M₂ * H₁ + C Polynomial.X ^ M₁ * H₂,
      vw k r ^ M₂ * c₁ + vw k r ^ M₁ * c₂, ?_⟩
    simp only [map_add, map_mul, map_pow, lw]
    linear_combination vw k r ^ M₂ * h₁ + vw k r ^ M₁ * h₂
  | mul_X G i h =>
    obtain ⟨M, H, c, h⟩ := h
    revert i
    refine fin_cases' ?_ ?_ ?_
    · refine ⟨M + (r * e - 1), -(H * ∏ j, X j ^ e), c * (vw k r ^ (r * e - 1) * vx k r) + lam k r H, ?_⟩
      simp only [map_neg, map_mul, map_prod, map_pow, lam_X]
      change _ * (G * vx k r) - _ = _
      rw [f] at h ⊢
      linear_combination (vw k r ^ (r * e - 1) * vx k r) * h
    · intro j
      refine ⟨M, H * X j, c * vy k r j, ?_⟩
      rw [map_mul, lam_X]
      change _ * (G * vy k r j) - _ = _
      linear_combination vy k r j * h
    · refine ⟨M, H * C Polynomial.X, c * vw k r, ?_⟩
      rw [map_mul, lw]
      change _ * (G * vw k r) - _ = _
      linear_combination vw k r * h

theorem w_not_dvd_f (e : ℕ) (h : 2 ≤ r * e) : ¬ vw k r ∣ f k r e := by
  rintro ⟨c, hc⟩
  have h1 := congrArg (aeval (Fin.snoc (fun _ => 1) 0 : Fin (r + 2) → k)) hc
  rw [f, map_add, map_mul, map_mul, map_pow, map_prod] at h1
  have hw : aeval (Fin.snoc (fun _ => 1) 0 : Fin (r + 2) → k) (vw k r) = 0 := by
    rw [vw, aeval_X, Fin.snoc_last]
  have hy : ∀ j, aeval (Fin.snoc (fun _ => 1) 0 : Fin (r + 2) → k) (vy k r j) = 1 := by
    intro j; rw [vy, aeval_X, Fin.snoc_castSucc]
  simp only [map_pow, hw, hy, one_pow, Finset.prod_const_one, zero_mul] at h1
  rw [zero_pow (by omega), mul_zero, zero_add] at h1
  exact one_ne_zero h1

theorem f_ne_zero (e : ℕ) (h : 2 ≤ r * e) : f k r e ≠ 0 :=
  fun h0 => w_not_dvd_f (k := k) e h (h0 ▸ dvd_zero _)

/-- The kernel of `Psi` is `(f)`. -/
theorem f_dvd_of_Psi {K : Type v} [Field K] (ι : Polynomial k →+* K) (hι : Function.Injective ι)
    (e : ℕ) (hre : 2 ≤ r * e) {G : Sr k r} (hG : Psi ι r e G = 0) : f k r e ∣ G := by
  obtain ⟨M, H, h⟩ := clear_x e G
  have h2 : map ι H = 0 := by
    obtain ⟨c, hc⟩ := h
    have := congrArg (Psi ι r e) hc
    rw [map_sub, map_mul, map_mul, hG, Psi_f ι hι, mul_zero, zero_mul, zero_sub, Psi_lam,
      neg_eq_zero] at this
    exact this
  have h3 : H = 0 := map_injective ι hι (by rw [h2, map_zero])
  rw [h3, map_zero, sub_zero] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, rfl⟩ := (X_prime (R := k) (i := Fin.last (r + 1))).pow_dvd_of_dvd_mul_left M
    (w_not_dvd_f e hre) (Dvd.intro _ hc)
  refine ⟨d, mul_left_cancel₀ (pow_ne_zero M (X_ne_zero (R := k) (Fin.last (r + 1)))) ?_⟩
  change vw k r ^ M * G = _
  rw [hc]; ring

/-- If `Psi G` has weight at least one then a power of `w` moves `G` into `J`. -/
theorem w_pow_mul_mem_J {K : Type v} [Field K] (ι : Polynomial k →+* K)
    (hι : Function.Injective ι) (q e : ℕ) {G : Sr k r}
    (hG : Psi ι r e G ∈ W0 K r (e * q) 1) : ∃ M, vw k r ^ M * G ∈ J k r q e := by
  obtain ⟨M, H, c, hc⟩ := clear_x e G
  refine ⟨M, ?_⟩
  have hf : f k r e * c ∈ J k r q e := Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
  have h2 : map ι H ∈ W0 K r (e * q) 1 := by
    have := congrArg (Psi ι r e) hc
    rw [map_sub, map_mul, map_mul, Psi_f ι hι, zero_mul, Psi_lam, sub_eq_zero] at this
    rw [← this]
    exact Ideal.mul_mem_left _ _ hG
  have h3 : lam k r H ∈ J k r q e := by
    rw [← support_sum_monomial_coeff H, map_sum]
    refine Ideal.sum_mem _ fun μ hμ => ?_
    have h4 := h2 μ (by
      rw [coeff_map, Ne, map_eq_zero_iff ι hι]; exact mem_support_iff.1 hμ)
    obtain ⟨j, hj⟩ : ∃ j, 1 ≤ μ j / (e * q) := by
      by_contra hcon
      push Not at hcon
      have : wt0 r (e * q) μ = 0 := Finset.sum_eq_zero fun j _ => Nat.lt_one_iff.1 (hcon j)
      omega
    have h5 : e * q ≤ μ j := by
      by_contra hlt
      rw [Nat.div_eq_of_lt (by omega)] at hj
      omega
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, map_prod]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) ?_)
    rw [map_pow, lam_X]
    exact Ideal.mem_of_dvd _ (pow_dvd_pow _ h5) (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  have : vw k r ^ M * G = f k r e * c + lam k r H := by linear_combination hc
  rw [this]
  exact Ideal.add_mem _ hf h3

end SYMB47
