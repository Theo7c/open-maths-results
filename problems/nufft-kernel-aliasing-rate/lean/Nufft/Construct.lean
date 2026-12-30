import Nufft.PaleyWiener
import Nufft.Sinc
/-!
# From one entire function to a family of kernels

A *generator* is one entire function `f`, bounded by 1 on the aliased bands (in the variable
`s = t²`) and at least `cosh κ` on the wanted band. Composing with Chebyshev polynomials gives
kernels for every width `w ≥ 1`.
-/
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Nufft

/-- A generator for the band `|t| ≤ b`, of type `πθ`, with size `cosh κ` on the wanted band. -/
structure Generator (b θ κ : ℝ) where
  /-- the entire function -/
  f : ℂ → ℂ
  /-- its values on the real line -/
  fr : ℝ → ℝ
  diff : Differentiable ℂ f
  real : ∀ s : ℝ, f s = fr s
  growth : ∃ C : ℝ, ∀ t : ℂ, ‖f (t^2)‖ ≤ C * Real.exp (Real.pi * θ * |t.im|)
  small₁ : ∀ s, (1 - b)^2 ≤ s → s ≤ (1 + b)^2 → |fr s| ≤ 1
  small₂ : ∀ s, (2 - b)^2 ≤ s → |fr s| ≤ 1
  large : ∀ s, 0 ≤ s → s ≤ b^2 → Real.cosh κ ≤ fr s

lemma norm_cheb_le (z : ℂ) {M : ℝ} (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) (j : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ j).eval z‖ ≤ (3 * M)^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp; linarith
  | more n h0 h1 =>
    have e : (Polynomial.Chebyshev.T ℂ ((n + 2 : ℕ) : ℤ)).eval z =
        2 * z * (Polynomial.Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).eval z -
          (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval z := by
      have := Polynomial.Chebyshev.T_add_two ℂ (n : ℤ)
      push_cast
      rw [this]; simp
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc _ ≤ 2 * M * (3 * M)^(n+1) + (3 * M)^n := by gcongr
      _ = (6 * M^2 + 1) * (3 * M)^n := by ring
      _ ≤ (9 * M^2) * (3 * M)^n := by gcongr; nlinarith
      _ = _ := by ring

lemma cosh_le_cheb {x κ : ℝ} (hκ : 0 ≤ κ) (hx : Real.cosh κ ≤ x) (j : ℕ) :
    Real.cosh (j * κ) ≤ (Polynomial.Chebyshev.T ℝ j).eval x := by
  have h1 : 1 ≤ x := (Real.one_le_cosh κ).trans hx
  have e : x = Real.cosh (Real.arcosh x) := (Real.cosh_arcosh h1).symm
  have h0 : 0 ≤ Real.arcosh x := Real.arcosh_nonneg h1
  have hle : κ ≤ Real.arcosh x := by
    rw [e, Real.cosh_le_cosh, abs_of_nonneg hκ, abs_of_nonneg h0] at hx
    exact hx
  rw [e, Polynomial.Chebyshev.T_real_cosh]
  rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  push_cast
  gcongr

/-- The aliased frequencies land in the two bands where the generator is small. -/
lemma band_cases {b t : ℝ} (hb : b < 1/2) (ht : |t| ≤ b) {m : ℤ} (hm : m ≠ 0) :
    ((1 - b)^2 ≤ (t + m)^2 ∧ (t + m)^2 ≤ (1 + b)^2) ∨ (2 - b)^2 ≤ (t + m)^2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rcases lt_trichotomy m (-1) with h | h | h
  · right
    have : (m:ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
    nlinarith
  · left; subst h; push_cast; constructor <;> nlinarith
  · rcases eq_or_lt_of_le (by omega : 1 ≤ m) with h' | h'
    · left; subst h'; push_cast; constructor <;> nlinarith
    · right
      have : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      nlinarith

/-- **The construction.** The constant is explicit in `θ`, `g` and a lower bound `V` of `S` on
the band. -/
theorem Generator.exists_kernel {b θ κ g V : ℝ} (G : Generator b θ κ) (hb0 : 0 < b)
    (hb : b < 1/2) (hθ : 0 < θ) (hg : 0 < g) (hκ : Real.pi * θ * g ≤ κ) (hV : 0 < V)
    (hVS : ∀ t : ℝ, |t| ≤ b → V ≤ SR t) {n N : ℝ} (hn : 0 < n) (hN : N / 2 = b * n)
    {w : ℝ} (hw : 1 ≤ w) :
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / n) ∧ Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      IsProper (realBand N) ψ n ∧
      aliasErr (realBand N) ψ n ≤ ENNReal.ofReal
        (2 * 3.162 / V * Real.exp (Real.pi * g * (1 + θ)) * Real.exp (-(Real.pi * g * w))) := by
  have hpi := Real.pi_pos
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  set j : ℕ := ⌊(w - 1) / θ⌋₊ with hj
  have hj1 : j * θ ≤ w - 1 := by
    have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ w - 1) hθ.le)
    rwa [← hj, le_div_iff₀ hθ] at this
  have hj2 : w - 1 < (j + 1) * θ := by
    have := Nat.lt_floor_add_one ((w - 1) / θ)
    rwa [← hj, div_lt_iff₀ hθ] at this
  obtain ⟨C₁, hC₁⟩ := G.growth
  obtain ⟨C₂, hC₂0, hC₂⟩ := SC_bound
  set M := max 1 C₁
  set F : ℂ → ℂ := fun t => (Polynomial.Chebyshev.T ℂ j).eval (G.f (t^2)) * SC t with hF
  set Fr : ℝ → ℝ := fun t => (Polynomial.Chebyshev.T ℝ j).eval (G.fr (t^2)) * SR t with hFr
  have hFreal : ∀ t : ℝ, F t = Fr t := by
    intro t
    simp only [hF, hFr]
    rw [SC_real, ← Complex.ofReal_pow, G.real, Complex.ofReal_mul,
      Polynomial.Chebyshev.complex_ofReal_eval_T]
  have hFd : Differentiable ℂ F := by
    refine Differentiable.mul ?_ differentiable_SC
    exact (Polynomial.differentiable _).comp (G.diff.comp (differentiable_id.pow 2))
  have hPW : PW F (Real.pi * w) ((3 * M)^j * C₂) := by
    intro z
    simp only [hF, norm_mul]
    have h1 : ‖G.f (z^2)‖ ≤ M * Real.exp (Real.pi * θ * |z.im|) :=
      (hC₁ z).trans (by gcongr; exact le_max_right _ _)
    have h2 := norm_cheb_le (G.f (z^2)) (M := M * Real.exp (Real.pi * θ * |z.im|))
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (by positivity))) h1 j
    have h3 : (3 * (M * Real.exp (Real.pi * θ * |z.im|)))^j * Real.exp (Real.pi * |z.im|) ≤
        (3 * M)^j * Real.exp (Real.pi * w * |z.im|) := by
      rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      gcongr
      have : 0 ≤ Real.pi * |z.im| := by positivity
      nlinarith
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc _ ≤ (3 * (M * Real.exp (Real.pi * θ * |z.im|)))^j *
          (C₂ * Real.exp (Real.pi * |z.im|) * (1 + z.re^2)⁻¹ * (1 + |z.re|)⁻¹) := by
          gcongr; exact hC₂ z
      _ = ((3 * (M * Real.exp (Real.pi * θ * |z.im|)))^j * Real.exp (Real.pi * |z.im|)) *
          (C₂ * (1 + z.re^2)⁻¹ * (1 + |z.re|)⁻¹) := by ring
      _ ≤ ((3 * M)^j * Real.exp (Real.pi * w * |z.im|)) *
          (C₂ * (1 + z.re^2)⁻¹ * (1 + |z.re|)⁻¹) := by gcongr
      _ = _ := by ring
  obtain ⟨ψ, hψ, hc, he, hft⟩ := Nufft.exists_kernel hFd hPW (by positivity)
    (fun t => by rw [hFreal, Complex.ofReal_im])
    (fun t => by
      have : (-(t:ℂ)) = ((-t : ℝ) : ℂ) := by push_cast; rfl
      rw [this, hFreal, hFreal]; simp only [hFr]; rw [neg_sq, SR_neg]) hn
  have hft' : ∀ ξ, ft ψ ξ = Fr (ξ / n) := fun ξ => by rw [hft, hFreal]
  -- sizes
  have hband : ∀ k ∈ realBand N, |k / n| ≤ b := by
    intro k hk
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact hN ▸ hk
  have hshift : ∀ k (m : ℤ), (k + m * n) / n = k / n + m := fun k m => by field_simp
  have hsmall : ∀ k ∈ realBand N, ∀ m : ℤ, m ≠ 0 →
      ‖ft ψ (k + m * n)‖ ≤ shiftBound m.natAbs := by
    intro k hk m hm
    have ht := hband k hk
    rw [hft', hshift, Complex.norm_real, Real.norm_eq_abs]
    simp only [hFr]
    rw [abs_mul]
    have h1 : |G.fr ((k/n + m)^2)| ≤ 1 := by
      rcases band_cases hb ht hm with h | h
      · exact G.small₁ _ h.1 h.2
      · exact G.small₂ _ h
    have h2 := Polynomial.Chebyshev.abs_eval_T_real_le_one (j : ℤ) h1
    calc _ ≤ 1 * |SR (k/n + m)| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact SR_shift_le (ht.trans hb.le) hm
  have hlarge : ∀ k ∈ realBand N, V * (Real.exp (j * κ) / 2) ≤ ‖ft ψ k‖ := by
    intro k hk
    have ht := hband k hk
    rw [hft', Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    simp only [hFr]
    have h1 := G.large ((k/n)^2) (sq_nonneg _) (sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2)
    have h2 := cosh_le_cheb hκ0 h1 j
    have h3 : Real.exp (j * κ) / 2 ≤ Real.cosh (j * κ) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(j * κ))]
    rw [mul_comm]
    gcongr
    · exact (by positivity : (0:ℝ) ≤ Real.exp (j * κ) / 2).trans (h3.trans h2)
    · exact h3.trans h2
    · exact hVS _ ht
  have hB : HasSum (fun m : {m : ℤ // m ≠ 0} => shiftBound (m : ℤ).natAbs) 3.162 :=
    hasSum_shiftBound_ne
  have hsum : ∀ k ∈ realBand N, Summable fun m : {m : ℤ // m ≠ 0} => ‖ft ψ (k + (m : ℤ) * n)‖ :=
    fun k hk => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => hsmall k hk m m.2) hB.summable
  have hnum : ∀ k ∈ realBand N, ∀ x : ℝ, ‖aliasSum ψ n k x‖ ≤ 3.162 := by
    intro k hk x
    unfold aliasSum
    refine tsum_of_norm_bounded hB fun m => ?_
    have : Complex.I * ((k + (m : ℤ) * n : ℝ) : ℂ) * x =
        (((k + (m : ℤ) * n) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hsmall k hk m m.2
  have hden : ENNReal.ofReal (V * (Real.exp (j * κ) / 2)) ≤ bandMin (realBand N) ψ := by
    refine le_iInf₂ fun k hk => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hlarge k hk)
  have hdpos : 0 < V * (Real.exp (j * κ) / 2) := by positivity
  refine ⟨ψ, hψ, hc, he, ⟨hsum, (ENNReal.ofReal_pos.mpr hdpos).trans_le hden⟩, ?_⟩
  have hnum' : (⨆ k ∈ realBand N, ⨆ x : ℝ, ‖aliasSum ψ n k x‖ₑ) ≤ ENNReal.ofReal 3.162 := by
    refine iSup₂_le fun k hk => iSup_le fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnum k hk x)
  calc aliasErr (realBand N) ψ n
      ≤ ENNReal.ofReal 3.162 / ENNReal.ofReal (V * (Real.exp (j * κ) / 2)) :=
        ENNReal.div_le_div hnum' hden
    _ = ENNReal.ofReal (3.162 / (V * (Real.exp (j * κ) / 2))) :=
        (ENNReal.ofReal_div_of_pos hdpos).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 3.162 / (V * (Real.exp (j * κ) / 2)) =
            2 * 3.162 / V * Real.exp (-(j * κ)) := by
          rw [Real.exp_neg]; field_simp
        rw [e, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
        gcongr
        have h1 : j * (Real.pi * θ * g) ≤ j * κ := by gcongr
        have h2 : 0 ≤ Real.pi * g * ((j + 1) * θ - (w - 1)) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith

end Nufft
