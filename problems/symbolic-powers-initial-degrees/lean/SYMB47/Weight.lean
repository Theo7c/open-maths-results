import Mathlib

/-! Ideals of polynomials all of whose monomials have weight at least `n`. -/

open MvPolynomial

namespace SYMB47

variable {σ R : Type*} [CommRing R]

/-- Polynomials whose monomials all have weight at least `n`. -/
def W (R : Type*) [CommRing R] (wt : (σ →₀ ℕ) → ℕ) (h : ∀ a b, wt a + wt b ≤ wt (a + b)) (n : ℕ) :
    Ideal (MvPolynomial σ R) where
  carrier := {g | ∀ μ, g.coeff μ ≠ 0 → n ≤ wt μ}
  zero_mem' := by intro μ hμ; simp at hμ
  add_mem' := by
    intro a b ha hb μ hμ
    by_cases h1 : a.coeff μ = 0
    · refine hb μ fun h2 => hμ ?_
      simp [h1, h2]
    · exact ha μ h1
  smul_mem' := by
    classical
    intro c g hg μ hμ
    rw [smul_eq_mul, coeff_mul] at hμ
    obtain ⟨⟨a, b⟩, hab, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have h1 := hg b (right_ne_zero_of_mul h0)
    have h2 := h a b
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hab] at h2
    omega

variable {wt : (σ →₀ ℕ) → ℕ} {hw : ∀ a b, wt a + wt b ≤ wt (a + b)}

theorem mem_W {n : ℕ} {g : MvPolynomial σ R} :
    g ∈ W R wt hw n ↔ ∀ μ, g.coeff μ ≠ 0 → n ≤ wt μ := Iff.rfl

theorem monomial_mem_W {n : ℕ} {μ : σ →₀ ℕ} (c : R) (h : n ≤ wt μ) :
    monomial μ c ∈ W R wt hw n := by
  classical
  intro ν hν
  rw [coeff_monomial] at hν
  split_ifs at hν with h1
  · exact h1 ▸ h
  · exact absurd rfl hν

theorem W_mul_le (m n : ℕ) : W R wt hw m * W R wt hw n ≤ W R wt hw (m + n) := by
  classical
  rw [Ideal.mul_le]
  intro a ha b hb μ hμ
  rw [coeff_mul] at hμ
  obtain ⟨⟨i, j⟩, hij, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have h1 := ha i (left_ne_zero_of_mul h0)
  have h2 := hb j (right_ne_zero_of_mul h0)
  have h3 := hw i j
  rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hij] at h3
  omega

theorem W_pow_le (n : ℕ) : W R wt hw 1 ^ n ≤ W R wt hw n := by
  induction n with
  | zero => intro g _ μ _; exact Nat.zero_le _
  | succ n ih => rw [pow_succ]; exact (Ideal.mul_mono_left ih).trans (W_mul_le n 1)

/-- Cancelling a factor with nonzero constant term. -/
theorem mem_W_of_mul [IsDomain R] {n : ℕ} {s g : MvPolynomial σ R} (hs : s.coeff 0 ≠ 0)
    (h : s * g ∈ W R wt hw n) : g ∈ W R wt hw n := by
  classical
  suffices H : ∀ N : ℕ, ∀ μ : σ →₀ ℕ, μ.degree = N → g.coeff μ ≠ 0 → n ≤ wt μ from
    fun μ hμ => H _ μ rfl hμ
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro μ hN hμ
    by_contra hlt
    apply hlt
    apply h
    rw [coeff_mul, Finset.sum_eq_single (0, μ)]
    · exact mul_ne_zero hs hμ
    · rintro ⟨a, b⟩ hab hne
      by_contra h0
      have hb := right_ne_zero_of_mul h0
      have hab' : a + b = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have ha : a ≠ 0 := by
        rintro rfl
        rw [zero_add] at hab'
        exact hne (by rw [hab'])
      have hd : a.degree + b.degree = N := by rw [← hN, ← hab', map_add]
      have ha' : a.degree ≠ 0 := fun h => ha ((Finsupp.degree_eq_zero_iff a).1 h)
      have h1 := ih b.degree (by omega) b rfl hb
      have h2 := hw a b
      rw [hab'] at h2
      omega
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add μ)) h

theorem prod_X_pow {τ : Type*} [Fintype τ] (b : τ → ℕ) :
    ∏ j, (X j : MvPolynomial τ R) ^ b j = monomial (Finsupp.equivFunOnFinite.symm b) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp

/-- Weight on monomials in `F = X none` and `y_j = X (some j)`. -/
def wt1 (r c : ℕ) (μ : Option (Fin r) →₀ ℕ) : ℕ := μ none + ∑ j, μ (some j) / c
/-- Weight on monomials in the `y_j`. -/
def wt0 (r c : ℕ) (μ : Fin r →₀ ℕ) : ℕ := ∑ j, μ j / c

theorem wt0_add (r c : ℕ) (a b : Fin r →₀ ℕ) : wt0 r c a + wt0 r c b ≤ wt0 r c (a + b) := by
  rw [wt0, wt0, wt0, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => Nat.div_add_div_le_add_div

theorem wt1_add (r c : ℕ) (a b : Option (Fin r) →₀ ℕ) :
    wt1 r c a + wt1 r c b ≤ wt1 r c (a + b) := by
  have : ∑ j, a (some j) / c + ∑ j, b (some j) / c ≤ ∑ j, (a + b) (some j) / c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => Nat.div_add_div_le_add_div
  simp only [wt1, Finsupp.add_apply] at *
  omega

abbrev W1 (R : Type*) [CommRing R] (r c n : ℕ) := W R (wt1 r c) (wt1_add r c) n
abbrev W0 (R : Type*) [CommRing R] (r c n : ℕ) := W R (wt0 r c) (wt0_add r c) n

/-- Setting `F = 0`. -/
noncomputable def theta (R : Type*) [CommRing R] (r : ℕ) :
    MvPolynomial (Option (Fin r)) R →ₐ[R] MvPolynomial (Fin r) R :=
  aeval fun o => o.elim 0 X

theorem theta_mem {r c n : ℕ} {g : MvPolynomial (Option (Fin r)) R} (hg : g ∈ W1 R r c n) :
    theta R r g ∈ W0 R r c n := by
  rw [← support_sum_monomial_coeff g, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have h := hg μ (mem_support_iff.1 hμ)
  rw [theta, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option]
  simp only [Option.elim]
  by_cases h0 : μ none = 0
  · rw [h0, pow_zero, one_mul, prod_X_pow]
    refine Ideal.mul_mem_left _ _ (monomial_mem_W _ ?_)
    simpa [wt1, wt0, h0] using h
  · rw [zero_pow h0, zero_mul, mul_zero]; exact Ideal.zero_mem _

/-- Cancelling `F` lowers the weight by one. -/
theorem mem_W1_of_X_mul {r c n : ℕ} {g : MvPolynomial (Option (Fin r)) R}
    (h : X none * g ∈ W1 R r c (n + 1)) : g ∈ W1 R r c n := by
  intro μ hμ
  have := h (Finsupp.single none 1 + μ) (by rwa [coeff_X_mul])
  simp [wt1] at this ⊢
  omega

end SYMB47
