import SYMB47A.Defs

/-! `Q`-th roots over a perfect field of characteristic `p`, `Q = p^a`: the map `root` with
`root (c^Q g) = c root g` and `root 1 = 1`, and the fact that a polynomial with zero partial derivatives
is a `p`-th power. -/

open MvPolynomial

namespace SYMB47A

variable {σ k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The `Q`-th root in `k`. -/
noncomputable def kroot (a : ℕ) : k ≃+* k :=
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  (iterateFrobeniusEquiv k p a).symm

theorem kroot_pow (a : ℕ) (r : k) : kroot p a r ^ p ^ a = r := by
  have : PerfectRing k p := PerfectField.toPerfectRing p
  exact (iterateFrobeniusEquiv k p a).apply_symm_apply r

theorem kroot_of_pow (a : ℕ) (r : k) : kroot p a (r ^ p ^ a) = r := by
  have : PerfectRing k p := PerfectField.toPerfectRing p
  exact (iterateFrobeniusEquiv k p a).symm_apply_apply r

open Classical in
/-- Keep the monomials whose exponents are all divisible by `m`, and divide those exponents by `m`. -/
noncomputable def contract (m : ℕ) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (basisMonomials σ k).constr k fun e =>
    if ∃ e', e = m • e' then monomial (e.mapRange (· / m) (Nat.zero_div m)) 1 else 0

omit [PerfectField k] in
theorem contract_smul {m : ℕ} (hm : 0 < m) (e : σ →₀ ℕ) (r : k) :
    contract m (monomial (m • e) r) = monomial e r := by
  have h : (monomial (m • e) r : MvPolynomial σ k) = r • basisMonomials σ k (m • e) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, contract, Module.Basis.constr_basis, ite_eq_left ⟨e, rfl⟩, smul_monomial, smul_eq_mul, mul_one]
  have h1 : (m • e).mapRange (· / m) (Nat.zero_div m) = e := by
    ext i
    simp [Nat.mul_div_cancel_left _ hm]
  rw [h1]

omit [PerfectField k] in
theorem contract_other {m : ℕ} (e : σ →₀ ℕ) (r : k) (he : ¬ ∃ e', e = m • e') :
    contract m (monomial e r) = 0 := by
  have h : (monomial e r : MvPolynomial σ k) = r • basisMonomials σ k e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, contract, Module.Basis.constr_basis, ite_eq_right he, smul_zero]

/-- The `Q`-th root of the part of `g` whose exponents are divisible by `Q`. -/
noncomputable def root (a : ℕ) : MvPolynomial σ k →+ MvPolynomial σ k :=
  (MvPolynomial.map (kroot (k := k) p a).toRingHom).toAddMonoidHom.comp (contract (p ^ a)).toAddMonoidHom

theorem root_apply (a : ℕ) (g : MvPolynomial σ k) :
    root p a g = MvPolynomial.map (kroot (k := k) p a).toRingHom (contract (p ^ a) g) := rfl

theorem root_pow_mul (a : ℕ) (c g : MvPolynomial σ k) : root p a (c ^ p ^ a * g) = c * root p a g := by
  have hp : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos _
  induction c using MvPolynomial.induction_on' with
  | add c d hc hd => rw [add_pow_char_pow, add_mul, map_add, hc, hd, add_mul]
  | monomial u r =>
    induction g using MvPolynomial.induction_on' with
    | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add]
    | monomial e s =>
      rw [monomial_pow, monomial_mul_monomial, root_apply, root_apply]
      by_cases he : ∃ e', e = p ^ a • e'
      · obtain ⟨e', rfl⟩ := he
        rw [← smul_add, contract_smul hp, contract_smul hp, map_monomial, map_monomial, monomial_mul_monomial]
        congr 1
        change kroot p a _ = _ * kroot p a s
        rw [map_mul, kroot_of_pow]
      · rw [contract_other _ _ he, contract_other, map_zero, mul_zero]
        rintro ⟨w, hw⟩
        refine he ⟨w - u, ?_⟩
        ext i
        have := DFunLike.congr_fun hw i
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply] at this ⊢
        rw [Nat.mul_sub]; omega

theorem root_one (a : ℕ) : root p a (1 : MvPolynomial σ k) = 1 := by
  have hp : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos _
  have h := contract_smul (k := k) hp (0 : σ →₀ ℕ) 1
  rw [smul_zero] at h
  rw [root_apply, show (1 : MvPolynomial σ k) = monomial 0 1 from rfl, h, map_monomial, map_one]

theorem root_of_pow (a : ℕ) (c : MvPolynomial σ k) : root p a (c ^ p ^ a) = c := by
  have h := root_pow_mul p a c 1
  rwa [mul_one, root_one, mul_one] at h

/-- A form with zero partial derivatives is the `p`-th power of a form. -/
theorem exists_pow_of_pderiv {F : MvPolynomial σ k} {d : ℕ} (hF : F.IsHomogeneous d)
    (h : ∀ i, pderiv i F = 0) (h0 : F ≠ 0) :
    ∃ G : MvPolynomial σ k, ∃ e, F = G ^ p ∧ G.IsHomogeneous e ∧ d = p * e := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdvd : ∀ m ∈ F.support, ∀ i, p ∣ m i := by
    intro m hm i
    by_cases hi : m i = 0
    · rw [hi]; exact dvd_zero _
    have h1 : (pderiv i F).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; rfl
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [hj]
    rw [coeff_pderiv, h2] at h1
    have h3 : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by simp; omega
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, h3] at h1
    exact (CharP.cast_eq_zero_iff k p _).1 ((mul_eq_zero.1 h1).resolve_left (mem_support_iff.1 hm))
  have hsm : ∀ m ∈ F.support, p • m.mapRange (· / p) (Nat.zero_div p) = m := by
    intro m hm
    ext i
    simp [Nat.mul_div_cancel' (hdvd m hm i)]
  have hdeg : ∀ m ∈ F.support, d = p * (m.mapRange (· / p) (Nat.zero_div p)).degree := by
    intro m hm
    rw [← smul_eq_mul, ← map_nsmul, hsm m hm]
    exact (hF.degree_eq_sum_deg_support hm)
  obtain ⟨m₀, hm₀⟩ := support_nonempty.2 h0
  refine ⟨∑ m ∈ F.support, monomial (m.mapRange (· / p) (Nat.zero_div p)) (kroot p 1 (F.coeff m)),
    (m₀.mapRange (· / p) (Nat.zero_div p)).degree, ?_, ?_, hdeg _ hm₀⟩
  · rw [sum_pow_char]
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := kroot_pow p 1 (F.coeff m)
    rw [pow_one] at this
    rw [monomial_pow, hsm m hm, this]
  · refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
    exact Nat.eq_of_mul_eq_mul_left hp ((hdeg m hm).symm.trans (hdeg _ hm₀))

include p in
/-- Every nonzero form of positive degree is `H^q`, with `H` a form having a nonzero partial derivative. -/
theorem exists_eq_pow (d : ℕ) : ∀ F : MvPolynomial σ k, F.IsHomogeneous d → F ≠ 0 → 0 < d →
    ∃ (H : MvPolynomial σ k) (q e : ℕ) (i : σ), 0 < q ∧ d = q * e ∧ F = H ^ q ∧ H.IsHomogeneous e ∧
      pderiv i H ≠ 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro F hF h0 hd
    by_cases h : ∀ i, pderiv i F = 0
    · obtain ⟨G, e, rfl, hG, rfl⟩ := exists_pow_of_pderiv p hF h h0
      have hp := (Fact.out : p.Prime).two_le
      have he : 0 < e := Nat.pos_of_mul_pos_left hd
      have hG0 : G ≠ 0 := by rintro rfl; exact h0 (zero_pow (by omega))
      obtain ⟨H, q, e', i, hq, rfl, rfl, hH, hi⟩ := ih e (by nlinarith) G hG hG0 he
      exact ⟨H, q * p, e', i, by positivity, by ring, by rw [pow_mul], hH, hi⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨F, 1, d, i, one_pos, (one_mul d).symm, (pow_one F).symm, hF, hi⟩

end SYMB47A
