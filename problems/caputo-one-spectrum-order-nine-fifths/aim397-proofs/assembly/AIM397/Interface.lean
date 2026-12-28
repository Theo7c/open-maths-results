import AIM397.Definitions
import NonrealZero.Defs
import Mathlib

/-!
# AIM 397: interface for the proof of Theorem M at `α = 9/5`

NOT CERTIFIED.  Definitions and statements only; nothing here is a proof.
"The paper" is the hand proof this follows, which is not in this folder; section numbers refer to it.
Every `Sec…` below is a `Prop` proved in another module; `Final.lean` joins them.

Values that Lean fixes by convention (divergent integral or sum = 0, `1/0 = 0`) are flagged where
they could occur; each `Sec…` states the convergence it relies on.
-/

open MeasureTheory Set

namespace AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-- The frozen statement of `theorem_M`, as a proposition.  `Match.lean` checks that it is the
same expression as in `Challenge`. -/
def StatementM : Prop :=
  ∃ p : ℝ → ℝ, ContinuousOn p (Icc (0 : ℝ) 1) ∧ (∃ t₀ ∈ Icc (0 : ℝ) 1, p t₀ ≠ 0) ∧
    ∃ D : ℂ → ℂ, IsCharFun (9 / 5) p D ∧ IsCharFun (9 / 5) (fun _ => 0) D

/-! ## Section 1: kernels, symbols, dilation operators

`alpha`, `c`, `d`, `b`, `N_B` are those of `NonrealZero.Defs`. -/

/-- `β = α - 1 = 4/5`. -/
noncomputable def beta : ℝ := 4 / 5

/-- `a(r) = r^α/d(r)` (1.2). -/
noncomputable def a (r : ℝ) : ℝ := r ^ alpha / d r

/-- `N_A(s) = ∫_0^∞ a(r)(1+r)^{-s} dr` (1.3). -/
noncomputable def N_A (s : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (a r : ℂ) * (1 + (r : ℂ)) ^ (-s)

/-- `E_{a,b}(z) = Σ_k z^k/Γ(ak+b)`; used for `a = α`, `b ≥ α`, where it converges everywhere. -/
noncomputable def ML (a b : ℝ) (z : ℂ) : ℂ := ∑' k : ℕ, z ^ k / ((Real.Gamma (a * k + b) : ℝ) : ℂ)

/-- `e(x) = x^{α-1}E_{α,α}(-λx^α)` (1.1), for `x ≥ 0`. -/
noncomputable def eKer (lam : ℂ) (x : ℝ) : ℂ :=
  ((x ^ (alpha - 1) : ℝ) : ℂ) * ML alpha alpha (-lam * ((x ^ alpha : ℝ) : ℂ))

/-- `w(x) = xE_{α,2}(-λx^α)` (1.1), for `x ≥ 0`. -/
noncomputable def wKer (lam : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ML alpha 2 (-lam * ((x ^ alpha : ℝ) : ℂ))

/-- `A(x) = c∫_0^∞ e^{-xr}a(r)dr` (1.2). -/
noncomputable def Afun (x : ℝ) : ℝ := c * ∫ r in Ioi (0 : ℝ), Real.exp (-(x * r)) * a r

/-- `B(x) = c∫_0^∞ e^{-xr}b(r)dr` (1.2). -/
noncomputable def Bfun (x : ℝ) : ℝ := c * ∫ r in Ioi (0 : ℝ), Real.exp (-(x * r)) * b r

/-- `(T_A f)(v) = ∫_0^∞ f(v/(1+r)) a(r)dr/(1+r)` (1.3). -/
noncomputable def TA (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), f (v / (1 + r)) * (a r / (1 + r))

/-- `(T_B f)(v) = ∫_0^∞ f(v/(1+r)) b(r)dr/(1+r)` (1.3). -/
noncomputable def TB (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), f (v / (1 + r)) * (b r / (1 + r))

/-- `(Jf)(t) = f(1-t)`. -/
def J (f : ℝ → ℝ) (t : ℝ) : ℝ := f (1 - t)

/-- `L = T_B + T_A J` as an operation on functions (5.2). -/
noncomputable def Lfun (f : ℝ → ℝ) (v : ℝ) : ℝ := TB f v + TA (J f) v

/-- Lebesgue measure on the unit simplex `{x ≥ 0, Σ_{i∈S} x_i = 1, x_i = 0 for i ∉ S}`, taken in
all coordinates of `S` but one (the least index; the choice does not matter).  Total mass
`1/(|S|-1)!`; a point mass `1` if `|S| = 1`; the zero measure if `S = ∅` (never used). -/
noncomputable def simplex {N : ℕ} (S : Finset (Fin N)) : Measure (Fin N → ℝ) :=
  if h : S.Nonempty then
    Measure.map (fun x => Function.update x (S.min' h) (1 - ∑ j ∈ S.erase (S.min' h), x j))
      ((Measure.pi fun i => if i ∈ S.erase (S.min' h) then (volume : Measure ℝ)
          else Measure.dirac 0).restrict
        {x | (∀ i, 0 ≤ x i) ∧ ∑ j ∈ S.erase (S.min' h), x j ≤ 1})
  else 0

/-- `x_h = l_h + … + l_n` for `h = 1, …, n`; here `h : Fin n` stands for `h+1`. -/
def tail {n : ℕ} (l : Fin (n + 1) → ℝ) (h : Fin n) : ℝ := ∑ i ∈ Finset.Ici h.succ, l i

/-- `f_n(λ)`, formula (1.1).  For `n = 0` it is `w(1)`. -/
noncomputable def fTerm (p : ℝ → ℝ) (n : ℕ) (lam : ℂ) : ℂ :=
  ∫ l : Fin (n + 1) → ℝ,
    (∏ i : Fin n, eKer lam (l i.castSucc)) * wKer lam (l (Fin.last n)) *
      ((∏ h : Fin n, p (tail l h) : ℝ) : ℂ) ∂(simplex Finset.univ)

/-! ## Section 4: the spaces `X` and `Y` -/

/-- `X` in coordinates: `p` corresponds to `(p(0), t^δ p')` in `ℝ × L²(0,1)`.  The norm is the
maximum of the two norms, equivalent to the paper's sum.  `Assembly.mem_X_iff` proves that the
functions `toFun δ x` are exactly the paper's `X`. -/
abbrev X : Type := ℝ × Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- The function `p(t) = p(0) + ∫_0^t s^{-δ} g(s) ds` with coordinates `(p(0), g)`.  Only its
values on `[0,1]` matter. -/
noncomputable def toFun (δ : ℝ) (x : X) (t : ℝ) : ℝ :=
  x.1 + ∫ s in (0 : ℝ)..t, s ^ (-δ) * x.2 s

/-- The choice made in Section 3: `δ ∈ (0,1/2)` and `N_B ≠ 0` on the line `Re P = γ = 3/2 - δ`. -/
def Admissible (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 2 ∧ ∀ P : ℂ, P.re = 3 / 2 - δ → N_B P ≠ 0

/-- `T` is the operator `T_B : X → X`.  (There is at most one: `Assembly.RepTB.unique`.) -/
def RepTB (δ : ℝ) (T : X →L[ℝ] X) : Prop :=
  ∀ x : X, EqOn (toFun δ (T x)) (TB (toFun δ x)) (Icc 0 1)

instance isClosed_ker (T : X →L[ℝ] X) : IsClosed (T.ker : Set X) := T.isClosed_ker

/-- `Y = T_B(X)` with the quotient norm, i.e. `X/ker T_B` (4.3). -/
abbrev Y (T : X →L[ℝ] X) : Type := X ⧸ T.ker

/-- The function on `[0,1]` that an element of `Y` stands for: the class of `s` is `T_B s`. -/
noncomputable def Yfun (δ : ℝ) (T : X →L[ℝ] X) (y : Y T) : ℝ → ℝ :=
  toFun δ (T.ker.liftQ (T : X →ₗ[ℝ] X) le_rfl y)

/-- `L` is the operator `T_B + T_A J : X → Y`.  (At most one: `Assembly.RepL.unique`.) -/
def RepL (δ : ℝ) (T : X →L[ℝ] X) (L : X →L[ℝ] Y T) : Prop :=
  ∀ x : X, EqOn (Yfun δ T (L x)) (Lfun (toFun δ x)) (Icc 0 1)

/-! ## Section 5: the map `Φ` -/

/-- `a_i = a` for `i < n` and `a_n = b` (5.1). -/
noncomputable def cutKer {n : ℕ} (i : Fin (n + 1)) : ℝ → ℝ := if i = Fin.last n then b else a

/-- The measure `∏_{i∈S} a_i(r_i)dr_i/(1+r_i)` on `(0,∞)^S`, with `r_i = 0` for `i ∉ S`. -/
noncomputable def cutMeasure {n : ℕ} (S : Finset (Fin (n + 1))) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun i =>
    if i ∈ S then
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (cutKer i r / (1 + r))
    else Measure.dirac 0

/-- `Λ = Σ_{i∈S} θ_i/(1+r_i)` (5.3). -/
noncomputable def Lam {n : ℕ} (S : Finset (Fin (n + 1))) (θ r : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i ∈ S, θ i / (1 + r i)

/-- The lengths `l_i(v)` below (5.3). -/
noncomputable def cutLen {n : ℕ} (S : Finset (Fin (n + 1))) (θ φ r : Fin (n + 1) → ℝ) (v : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  if i ∈ S then v * θ i / (1 + r i) else (1 - v * Lam S θ r) * φ i

/-- The density `D_{n,S}(v)`, formula (5.3), for nonempty proper `S`; `k = |S|`, `j = n+1-k`.
The integral is over one product measure. -/
noncomputable def Dens (p : ℝ → ℝ) (n : ℕ) (S : Finset (Fin (n + 1))) (v : ℝ) : ℝ :=
  c ^ S.card * v ^ (S.card - 1) *
    ∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      (1 - v * Lam S z.1 z.2.2) ^ (Sᶜ.card - 1) *
        ∏ h : Fin n, p (tail (cutLen S z.1 z.2.1 z.2.2 v) h)
      ∂((simplex S).prod ((simplex Sᶜ).prod (cutMeasure S)))

/-- `E_n(p)`, formula (5.4), for `n ≥ 1`. -/
noncomputable def E (n : ℕ) (p : ℝ → ℝ) (v : ℝ) : ℝ :=
  -(alpha / c) * ∑ S : Finset (Fin (n + 1)) with S.Nonempty ∧ S ≠ Finset.univ,
    (-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹ * Dens p n S v

/-- The Riemann-Liouville integral `I^κ f`, for `κ > 0` only (at `κ = 0` this formula is not the
identity).  In `Φ` only `κ ≥ β` occurs. -/
noncomputable def RL (κ : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  1 / Real.Gamma κ * ∫ s in Ioo (0 : ℝ) v, (v - s) ^ (κ - 1) * f s

/-- The terms of (5.5) with `n ≥ 2`, indexed by `m = n - 2`: `I^{(n-1)β}E_n(p)`. -/
noncomputable def PhiTerm (p : ℝ → ℝ) (m : ℕ) (v : ℝ) : ℝ := RL ((m + 1) * beta) (E (m + 2) p) v

/-- `Φ(p) = Lp + Σ_{n≥2} I^{(n-1)β}E_n(p)`, formula (5.5), as a function on `(0,1)`. -/
noncomputable def PhiFun (p : ℝ → ℝ) (v : ℝ) : ℝ := Lfun p v + ∑' m : ℕ, PhiTerm p m v

/-! ## The section statements -/

/-- Lemma 1.1: `Δ_p = Σ_n f_n`, absolutely.  Stated for continuous `p`, all that is used. -/
def Sec1Series : Prop :=
  ∀ p : ℝ → ℝ, ContinuousOn p (Icc (0 : ℝ) 1) → ∀ D : ℂ → ℂ, IsCharFun (9 / 5) p D →
    ∀ lam : ℂ, Summable (fun n => ‖fTerm p n lam‖) ∧ HasSum (fun n => fTerm p n lam) (D lam)

/-- Lemma 1.2 in the scaled form (1.2), the analyticity and convergence of the symbols (1.3) as far
as they are used, and Lemma 1.3. -/
def Sec1Kernels : Prop :=
  (IntegrableOn a (Ioi 0) ∧ IntegrableOn b (Ioi 0) ∧
    c * ∫ r in Ioi (0 : ℝ), a r = 1 / alpha ∧ c * ∫ r in Ioi (0 : ℝ), b r = 1 / alpha) ∧
  (∀ ρ y : ℝ, 0 < ρ → 0 ≤ y →
    eKer (-((ρ ^ alpha : ℝ) : ℂ)) y =
        ((ρ ^ (1 - alpha) * (Real.exp (ρ * y) / alpha - Afun (ρ * y)) : ℝ) : ℂ) ∧
      wKer (-((ρ ^ alpha : ℝ) : ℂ)) y =
        ((ρ⁻¹ * (Real.exp (ρ * y) / alpha - Bfun (ρ * y)) : ℝ) : ℂ)) ∧
  (∀ s : ℂ, 0 ≤ s.re →
    IntegrableOn (fun r : ℝ => (a r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0)) ∧
  DifferentiableOn ℂ N_A {s | 0 < s.re} ∧ DifferentiableOn ℂ N_B {s | 0 < s.re} ∧
  ∀ s : ℝ, 0 < s → (N_A s).im = 0 ∧ (N_B s).im = 0 ∧ 0 < (N_A s).re ∧ (N_A s).re < (N_B s).re

/-- Lemma 3.1, finiteness of the zeros of `N_B` in `Re P ≥ 1`, existence of an admissible line, and
Corollary 3.2 on every admissible line. -/
def Sec3 : Prop :=
  (∃ C : ℝ, ∀ P : ℂ, 1 ≤ P.re →
    ‖N_B P - (Real.Gamma beta : ℂ) * P ^ (-(beta : ℂ))‖ ≤ C * ‖P‖ ^ (-beta - 1) ∧
      ‖N_A P‖ ≤ C * ‖P‖ ^ (-beta - 2)) ∧
  {P : ℂ | 1 ≤ P.re ∧ N_B P = 0}.Finite ∧
  (∃ δ : ℝ, Admissible δ) ∧
  ∀ δ : ℝ, Admissible δ → ∃ C : ℝ, 0 < C ∧ ∀ P : ℂ, P.re = 3 / 2 - δ →
    C⁻¹ * ‖P‖ ^ (-beta) ≤ ‖N_B P‖ ∧ ‖N_A P / N_B P‖ ≤ C * ‖P‖ ^ (-2 : ℝ)

/-- Section 4: `T_B` is a bounded operator on `X`; its kernel has finite dimension at least 2
(Lemma 4.3); and Lemma 4.2 (powers lie in `X`, polynomials are dense). -/
def Sec4 : Prop :=
  ∀ δ : ℝ, Admissible δ →
    (∃ T : X →L[ℝ] X, RepTB δ T) ∧
    (∀ T : X →L[ℝ] X, RepTB δ T → FiniteDimensional ℝ T.ker ∧ 2 ≤ Module.finrank ℝ T.ker) ∧
    (∀ P : ℂ, 3 / 2 - δ < P.re → ∃ x y : X,
      EqOn (toFun δ x) (fun t => ((t : ℂ) ^ (P - 1)).re) (Icc 0 1) ∧
        EqOn (toFun δ y) (fun t => ((t : ℂ) ^ (P - 1)).im) (Icc 0 1)) ∧
    ∀ (x : X) (ε : ℝ), 0 < ε → ∃ (Q : Polynomial ℝ) (y : X),
      EqOn (toFun δ y) (fun t => Q.eval t) (Icc 0 1) ∧ ‖x - y‖ < ε

/-- Section 5: `E_1(p) = Lp`, and for `n ≥ 1` the Laplace formula (5.1) with a finite signed measure
`μ_n = P - N` on `[0,∞)` satisfying (5.2), whose restriction to `[0,1)` has the density
`-(c/α)E_n(p)` and in particular no atom at 0 (Lemma 5.1).  For continuous `p`. -/
def Sec5 : Prop :=
  ∀ (p : ℝ → ℝ) (M : ℝ), ContinuousOn p (Icc (0 : ℝ) 1) → (∀ t ∈ Icc (0 : ℝ) 1, |p t| ≤ M) →
    (∀ v ∈ Ioo (0 : ℝ) 1, E 1 p v = Lfun p v) ∧
    ∀ n : ℕ, 1 ≤ n → IntegrableOn (E n p) (Ioo 0 1) ∧
      ∃ P N : Measure ℝ, P (Iio 0) = 0 ∧ N (Iio 0) = 0 ∧
        P univ + N univ ≤ ENNReal.ofReal (2 ^ (n + 1) * M ^ n / n.factorial) ∧
        (∀ s : Set ℝ, MeasurableSet s → s ⊆ Ico 0 1 →
          (P s).toReal - (N s).toReal = -(c / alpha) * ∫ v in s, E n p v) ∧
        ∀ ρ : ℝ, 0 < ρ →
          ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) * fTerm p n (-((ρ ^ alpha : ℝ) : ℂ)) =
            ((ρ ^ (-((n - 1 : ℝ) * beta)) *
              ((∫ t in Ioo (0 : ℝ) 1, p t) ^ n / (n.factorial * alpha ^ (n + 1)) +
                ((∫ v, Real.exp (-(ρ * v)) ∂P) - ∫ v, Real.exp (-(ρ * v)) ∂N)) : ℝ) : ℂ)

/-- Section 6.  Lemma 6.1: `T_A J = T_B A_0` with `A_0` bounded on `X`.  Corollary 6.5: near 0 the
series (5.5) converges, uniformly on `(0,1)` (dominated by a summable `B`), and defines a `C¹` map
`Φ` into `Y` with `Φ(0) = 0` and `DΦ(0) = L`. -/
def Sec6 : Prop :=
  ∀ (δ : ℝ) (T : X →L[ℝ] X), Admissible δ → RepTB δ T →
    (∃ A₀ : X →L[ℝ] X, ∀ x : X,
      EqOn (toFun δ (T (A₀ x))) (TA (J (toFun δ x))) (Icc 0 1)) ∧
    ∀ L : X →L[ℝ] Y T, RepL δ T L →
      ∃ (r₀ : ℝ) (Φ : X → Y T), 0 < r₀ ∧
        (∀ x : X, ‖x‖ < r₀ →
          (∃ B : ℕ → ℝ, Summable B ∧
            ∀ m : ℕ, ∀ v ∈ Ioo (0 : ℝ) 1, |PhiTerm (toFun δ x) m v| ≤ B m) ∧
          ∀ v ∈ Ioo (0 : ℝ) 1,
            Summable (fun m => |PhiTerm (toFun δ x) m v|) ∧
              Yfun δ T (Φ x) v = PhiFun (toFun δ x) v) ∧
        ContDiffOn ℝ 1 Φ (Metric.ball 0 r₀) ∧ Φ 0 = 0 ∧ HasFDerivAt Φ L 0

/-- Corollary 7.2: `L` is Fredholm of index `dim ker T_B`. -/
def Sec7 : Prop :=
  ∀ (δ : ℝ) (T : X →L[ℝ] X) (L : X →L[ℝ] Y T), Admissible δ → RepTB δ T → RepL δ T L →
    L.IsFredholm ∧
      (Module.finrank ℝ L.ker : ℤ) - Module.finrank ℝ (Y T ⧸ L.range) = Module.finrank ℝ T.ker

/-- Lemma 8.1: `L` has dense range.  (Proposition 8.2 follows: `Assembly.prop_8_2`.) -/
def Sec8 : Prop :=
  ∀ (δ : ℝ) (T : X →L[ℝ] X) (L : X →L[ℝ] Y T), Admissible δ → RepTB δ T → RepL δ T L →
    DenseRange L

/-- Proposition 9.1: small solutions of `Φ(p) = 0` have the characteristic function of `0`. -/
def Sec9 : Prop :=
  ∀ δ : ℝ, Admissible δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x : X, ‖x‖ < ε₀ →
    (∀ v ∈ Ioo (0 : ℝ) 1, PhiFun (toFun δ x) v = 0) →
      ∀ D : ℂ → ℂ, IsCharFun (9 / 5) (fun _ => 0) D → IsCharFun (9 / 5) (toFun δ x) D

end AIM397.Assembly
