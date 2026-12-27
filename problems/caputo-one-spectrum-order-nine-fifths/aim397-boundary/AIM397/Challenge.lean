import AIM397.Definitions

/-!
# AIM 397: challenge interface (boundary draft, private)

NOT CERTIFIED.  STATEMENTS ONLY.  Every theorem below ends in `sorry` on purpose: nothing here is
proved, and compiling this file shows only that the statements are well formed.
A solution must never import this file.
Source: `../aim397-spec/SPEC.md`, draft 2, Sections 2 to 5.
-/

open MeasureTheory Set

namespace AIM397

/-! ## Guards (Section 5) -/

/-- Section 5: the constant `1/Γ(α)` is not a junk value. -/
theorem gamma_pos (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) : 0 < Real.Gamma α := by
  sorry

/-- Section 5, integrability lemma: the integrand of (V) is integrable for every `x ∈ [0,1]` and
every `u` continuous on `[0,1]`, whether or not `u` is a solution. -/
theorem integrand_integrable (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ)
    (hq : IsPotential q) (lam : ℂ) (u : ℝ → ℂ) (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (volterraIntegrand α q lam u x) (Ioo (0 : ℝ) x) volume := by
  sorry

/-! ## Theorems A, A′, Q, B, C, D (Section 4), for every order and every potential -/

/-- Theorem A: (V) has a solution, and any two solutions agree on `[0,1]`. -/
theorem theorem_A (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (lam : ℂ) :
    (∃ u : ℝ → ℂ, IsSolution α q lam u) ∧
      ∀ u v : ℝ → ℂ, IsSolution α q lam u → IsSolution α q lam v →
        EqOn u v (Icc (0 : ℝ) 1) := by
  sorry

/-- Theorem A′: there is exactly one characteristic function. -/
theorem theorem_A' (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q) :
    ∃! D : ℂ → ℂ, IsCharFun α q D := by
  sorry

/-- Theorem Q: a.e. equal potentials have the same solutions, hence the same characteristic
functions. -/
theorem theorem_Q (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q q' : ℝ → ℝ) (hq : IsPotential q)
    (hq' : IsPotential q') (h : PotentialEq q q') :
    (∀ (lam : ℂ) (u : ℝ → ℂ), IsSolution α q lam u ↔ IsSolution α q' lam u) ∧
      ∀ D : ℂ → ℂ, IsCharFun α q D ↔ IsCharFun α q' D := by
  sorry

/-- Theorem B: every characteristic function is entire. -/
theorem theorem_B (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) : Differentiable ℂ D := by
  sorry

/-- Theorem C: if `s > 0` and `s ≥ ‖q‖_∞`, then `D(-s)` is real and at least `1`. -/
theorem theorem_C (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) (s : ℝ) (hs : 0 < s)
    (hqs : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), |q t| ≤ s) :
    (D (-(s : ℂ))).im = 0 ∧ 1 ≤ (D (-(s : ℂ))).re := by
  sorry

/-- Consequence of B and C stated in Section 4: every order is finite and zeros are isolated.
The middle clause (Section 2.3) says that the order is `0` exactly where `D` does not vanish. -/
theorem theorem_C_orders (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) (lam : ℂ) :
    ord D lam ≠ ⊤ ∧ (ord D lam = 0 ↔ D lam ≠ 0) ∧
      ∀ᶠ z in nhdsWithin lam {lam}ᶜ, D z ≠ 0 := by
  sorry

/-- Theorem D: characteristic functions commute with complex conjugation. -/
theorem theorem_D (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) (lam : ℂ) :
    D (starRingEnd ℂ lam) = starRingEnd ℂ (D lam) := by
  sorry

/-! ## Theorems M, M′, N (Section 4), with no hypothesis on the claim -/

/-- Theorem M: at `α = 9/5` some real `p`, continuous on `[0,1]` and not identically zero there,
has the same characteristic function as the zero potential. -/
theorem theorem_M :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc (0 : ℝ) 1) ∧ (∃ t₀ ∈ Icc (0 : ℝ) 1, p t₀ ≠ 0) ∧
      ∃ D : ℂ → ℂ, IsCharFun (9 / 5) p D ∧ IsCharFun (9 / 5) (fun _ => 0) D := by
  sorry

/-- Theorem M′: every `p` as in M is a potential, also in the strict sense, and is not a.e. zero
on `(0,1)`. -/
theorem theorem_M' (p : ℝ → ℝ) (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hne : ∃ t₀ ∈ Icc (0 : ℝ) 1, p t₀ ≠ 0) :
    IsPotential p ∧ IsStrictPotential p ∧ ¬ PotentialEq p (fun _ => 0) := by
  sorry

/-- Theorem N, the headline: the exact negation of the target. -/
theorem theorem_N : NegTarget397 := by
  sorry

/-- Theorem N, second form: the target is false. -/
theorem theorem_N_not_target : ¬ Target397 := by
  sorry

/-! ## Other forms of the target (Section 2.4) -/

/-- The target over strict potentials is equivalent to the target. -/
theorem target_iff_strict :
    Target397 ↔
      ∀ α : ℝ, 1 < α → α < 2 →
        ∀ q₁ q₂ : ℝ → ℝ, IsStrictPotential q₁ → IsStrictPotential q₂ →
          ∀ D₁ D₂ : ℂ → ℂ, IsCharFun α q₁ D₁ → IsCharFun α q₂ D₂ →
            (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) → PotentialEq q₁ q₂ := by
  sorry

/-- The target over the quotient `L^∞((0,1); ℝ)` is equivalent to the target.  By Theorem Q the
representative of a class does not matter. -/
theorem target_iff_Linfty :
    Target397 ↔
      ∀ α : ℝ, 1 < α → α < 2 →
        ∀ q₁ q₂ : Lp ℝ ⊤ (volume.restrict (Ioo (0 : ℝ) 1)),
          ∀ D₁ D₂ : ℂ → ℂ, IsCharFun α q₁ D₁ → IsCharFun α q₂ D₂ →
            (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) → q₁ = q₂ := by
  sorry

/-! ## Sanity checks 1 and 2 (Section 5).  Check 3 is `theorem_Q`. -/

/-- Sanity check 1: `D(lam) = Σ_k (-lam)^k / Γ(αk + 2)` for the zero potential, with absolute
summability stated, and `D(0) = 1`. -/
theorem sanity_series (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (D : ℂ → ℂ)
    (hD : IsCharFun α (fun _ => 0) D) :
    (∀ lam : ℂ,
      Summable (fun k : ℕ => ‖(-lam) ^ k / ((Real.Gamma (α * k + 2) : ℝ) : ℂ)‖) ∧
        HasSum (fun k : ℕ => (-lam) ^ k / ((Real.Gamma (α * k + 2) : ℝ) : ℂ)) (D lam)) ∧
      D 0 = 1 := by
  sorry

/-- Sanity check 2, shift: a constant potential `c` translates the characteristic function. -/
theorem sanity_shift (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (c : ℝ) (D D₀ : ℂ → ℂ)
    (hD : IsCharFun α (fun _ => c) D) (hD₀ : IsCharFun α (fun _ => 0) D₀) (lam : ℂ) :
    D lam = D₀ (lam - (c : ℂ)) := by
  sorry

/-- Sanity check 2, monotonicity: `s ↦ D₀(-s)` is real and strictly increasing for `s ≥ 0`. -/
theorem sanity_strictMono (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (D₀ : ℂ → ℂ)
    (hD₀ : IsCharFun α (fun _ => 0) D₀) :
    (∀ s : ℝ, 0 ≤ s → (D₀ (-(s : ℂ))).im = 0) ∧
      StrictMonoOn (fun s : ℝ => (D₀ (-(s : ℂ))).re) (Ici 0) := by
  sorry

/-- Sanity check 2, conclusion: distinct constants have distinct characteristic functions. -/
theorem sanity_constants (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (c₁ c₂ : ℝ) (hc : c₁ ≠ c₂)
    (D₁ D₂ : ℂ → ℂ) (hD₁ : IsCharFun α (fun _ => c₁) D₁) (hD₂ : IsCharFun α (fun _ => c₂) D₂) :
    D₁ ≠ D₂ := by
  sorry

end AIM397
