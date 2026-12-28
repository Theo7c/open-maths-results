import Mathlib

/-!
# SYMB47: definitions and statements

Source: `paper-proof.md`. `S = k[x_0, ..., x_N]` is `MvPolynomial (Fin (N + 1)) k`.
-/

open MvPolynomial

namespace SYMB47

universe u

/-- The paper's symbolic power: `I^(n) = ⋂_{P ∈ Ass(S/I)} (I^n S_P ∩ S)`, embedded primes included. -/
noncomputable def symbolicPower {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) : Ideal S :=
  ⨅ (P : Ideal S) (hP : P ∈ associatedPrimes S (S ⧸ I)),
    haveI : P.IsPrime := hP.isPrime
    ((I ^ n).map (algebraMap S (Localization.AtPrime P))).comap
      (algebraMap S (Localization.AtPrime P))

/-- `α(I)`: the least degree of a nonzero form in `I`. -/
noncomputable def alpha {σ k : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) : ℕ :=
  sInf {d | ∃ F ∈ I, F ≠ 0 ∧ F.IsHomogeneous d}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Graded ideal for the standard grading. -/
def IsGraded {σ k : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) : Prop :=
  I.IsHomogeneous (homogeneousSubmodule σ k)

section Example
variable (k : Type u) [Field k] (r : ℕ)

/-- `S = k[x, y_1, ..., y_r, w]`: the variables are `0`, `1..r`, and `r + 1`. -/
abbrev Sr := MvPolynomial (Fin (r + 2)) k

/-- The variable `x`. -/
noncomputable def vx : Sr k r := X 0
/-- The variables `y_1, ..., y_r`. -/
noncomputable def vy (j : Fin r) : Sr k r := X j.succ.castSucc
/-- The variable `w`. -/
noncomputable def vw : Sr k r := X (Fin.last (r + 1))

/-- `P = (x, y_1, ..., y_r)`. -/
noncomputable def P : Ideal (Sr k r) := Ideal.span (insert (vx k r) (Set.range (vy k r)))

/-- `f = x w^(re-1) + y_1^e ⋯ y_r^e`. -/
noncomputable def f (e : ℕ) : Sr k r := vx k r * vw k r ^ (r * e - 1) + ∏ j, vy k r j ^ e

/-- The ideal `(f, y_1^(eq), ..., y_r^(eq))` of `S`. -/
noncomputable def J (q e : ℕ) : Ideal (Sr k r) :=
  Ideal.span (insert (f k r e) (Set.range fun j => vy k r j ^ (e * q)))

/-- `P` is the kernel of `x, y_j ↦ 0`, `w ↦ w`. -/
theorem P_eq_ker : P k r =
    RingHom.ker (aeval (Fin.snoc (fun _ => 0) Polynomial.X) : Sr k r →ₐ[k] Polynomial k) := by
  apply le_antisymm
  · rw [P, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · have : (0 : Fin (r + 2)) = Fin.castSucc 0 := rfl
      simp only [vx, SetLike.mem_coe, RingHom.mem_ker, aeval_X]
      rw [this, Fin.snoc_castSucc]
    · simp only [vy, SetLike.mem_coe, RingHom.mem_ker, aeval_X]
      rw [Fin.snoc_castSucc]
  · intro s hs
    have h : (Ideal.Quotient.mkₐ k (P k r)) =
        ((Ideal.Quotient.mkₐ k (P k r)).comp (Polynomial.aeval (vw k r))).comp
          (aeval (Fin.snoc (fun _ => 0) Polynomial.X) : Sr k r →ₐ[k] Polynomial k) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Polynomial.aeval_X]; rfl
      · rw [Fin.snoc_castSucc, map_zero, map_zero]
        refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ?_)
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
    rw [RingHom.mem_ker] at hs
    have h2 := DFunLike.congr_fun h s
    rw [AlgHom.comp_apply] at h2
    erw [hs] at h2
    rw [map_zero] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2

instance P_isPrime : (P k r).IsPrime := by
  rw [P_eq_ker]; exact RingHom.ker_isPrime _

/-- The paper's ideal `I = (f, y_1^(eq), ..., y_r^(eq)) S_P ∩ S`. -/
noncomputable def I (q e : ℕ) : Ideal (Sr k r) :=
  ((J k r q e).map (algebraMap (Sr k r) (Localization.AtPrime (P k r)))).comap
    (algebraMap (Sr k r) (Localization.AtPrime (P k r)))

end Example

/-- Theorem B, all stated parameters: `N = r + 1 ≥ 3`, any field of characteristic `p`,
`q ≥ r` a power of `p`, `e ≥ q`. The ideal is a proper nonzero graded `P`-primary ideal and
`α(I^(n)) = q ⌈n/r⌉` for all `n ≥ 1`. -/
def TheoremB : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (r a e : ℕ),
    2 ≤ r → r ≤ p ^ a → p ^ a ≤ e →
      IsGraded (I k r (p ^ a) e) ∧ I k r (p ^ a) e ≠ ⊥ ∧ I k r (p ^ a) e ≠ ⊤ ∧
      (I k r (p ^ a) e).IsPrimary ∧ (I k r (p ^ a) e).radical = P k r ∧
      ∀ n : ℕ, 1 ≤ n → alpha (symbolicPower (I k r (p ^ a) e) n) = p ^ a * ⌈(n / r : ℚ)⌉₊

/-- Consequence: for `N ≥ 3` and characteristic `p > 0` some graded ideal has
`α(I^((m-1)(N-1)+1)) = ... = α(I^(m(N-1)))` for every `m ≥ 1`, so no constant `A < N - 1` gives
`α(I^(n-A)) < α(I^(n))`, even for all large `n`. (`n - A` is truncated at `0`; `I^(0) = S`.) -/
def NoSmallerConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (N : ℕ), 3 ≤ N →
    ∃ I : Ideal (MvPolynomial (Fin (N + 1)) k), IsGraded I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
      (∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, (m - 1) * (N - 1) + 1 ≤ n → n ≤ m * (N - 1) →
        alpha (symbolicPower I n) = alpha (symbolicPower I (m * (N - 1)))) ∧
      ∀ A : ℕ, A < N - 1 →
        ¬ ∃ n₀ : ℕ, ∀ n ≥ n₀, alpha (symbolicPower I (n - A)) < alpha (symbolicPower I n)

/-- Question 4.6 for one `N` and one field: `α(I^(n-1)) < α(I^(n))` for all graded proper nonzero
`I` and all `n ≥ 1`. -/
def Question46 (k : Type u) [Field k] (N : ℕ) : Prop :=
  ∀ I : Ideal (MvPolynomial (Fin (N + 1)) k), IsGraded I → I ≠ ⊥ → I ≠ ⊤ →
    ∀ n : ℕ, 1 ≤ n → alpha (symbolicPower I (n - 1)) < alpha (symbolicPower I n)

/-- The answer to Question 4.6 is no for every `N ≥ 3` and every field of characteristic `p > 0`. -/
def Question46Fails : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (N : ℕ), 3 ≤ N → ¬ Question46 k N

/-! ### Sanity checks -/

theorem symbolicPower_zero {S : Type*} [CommRing S] (I : Ideal S) : symbolicPower I 0 = ⊤ := by
  simp [symbolicPower, Ideal.one_eq_top, Ideal.map_top]

/-- For a prime ideal, `P^(1) = P`. -/
example {S : Type*} [CommRing S] [IsNoetherianRing S] (Q : Ideal S) [hQ : Q.IsPrime] :
    symbolicPower Q 1 = Q := by
  have h := associatedPrimes.eq_singleton_of_isPrimary hQ.isPrimary
  rw [hQ.radical] at h
  apply le_antisymm
  · refine (iInf₂_le Q (h ▸ rfl)).trans ?_
    intro g hg
    rw [pow_one, Ideal.mem_comap,
      IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at hg
    obtain ⟨s, hs, hsg⟩ := hg
    exact (hQ.mem_or_mem hsg).resolve_left hs
  · refine le_iInf₂ fun _ _ => ?_
    rw [pow_one]
    exact Ideal.le_comap_map

/-- `α(S) = 0`. -/
example {σ k : Type*} [Field k] : alpha (⊤ : Ideal (MvPolynomial σ k)) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨1, trivial, one_ne_zero, isHomogeneous_one _ _⟩)

/-- `α((x_0)) = 1`. -/
example {k : Type*} [Field k] : alpha (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨X 0, Ideal.subset_span rfl, X_ne_zero _, isHomogeneous_X _ _⟩
  · refine le_csInf ⟨1, X 0, Ideal.subset_span rfl, X_ne_zero _, isHomogeneous_X _ _⟩ ?_
    rintro d ⟨F, hF, h0, hd⟩
    by_contra h
    obtain rfl : d = 0 := by omega
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.1 hF
    have hG : G ≠ 0 := right_ne_zero_of_mul h0
    have := hd.totalDegree h0
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) hG, totalDegree_X] at this
    omega

/-- The hand-checked case `N = 3`, `p = q = e = 2`: `f = x w^3 + y^2 z^2`. -/
example : f (ZMod 2) 2 2 = X 0 * X 3 ^ 3 + X 1 ^ 2 * X 2 ^ 2 := by
  simp [f, vx, vy, vw, Fin.prod_univ_two]

end SYMB47
