import ROBIN.Alpha1
open MeasureTheory Set Metric
open scoped Real ENNReal Nat

/-! Statements for all `α`. `area`, `perimeter`, `energy`, `F` come from `Alpha1.lean`.
For `α < 0` the real `sInf` in `F` could be a junk value, so the infimum is taken in `EReal`. -/
namespace RobinDisc

/-- Admissible trial functions: `C¹` on the plane, with nonzero `L²` norm on `Ω`. -/
def Adm (Ω : Set ℂ) (u : ℂ → ℝ) : Prop := ContDiff ℝ 1 u ∧ 0 < ∫ z in Ω, u z ^ 2

/-- `A` times the Rayleigh quotient of `u`, with boundary parameter `α/L`. -/
noncomputable def quot (Ω : Set ℂ) (α : ℝ) (u : ℂ → ℝ) : ℝ :=
  area Ω * (energy Ω (α / perimeter Ω) u / ∫ z in Ω, u z ^ 2)

/-- `F(Ω;α) = A · λ₁(Ω; α/L)` as an extended real number. -/
noncomputable def FE (Ω : Set ℂ) (α : ℝ) : EReal :=
  ⨅ u : {u : ℂ → ℝ // Adm Ω u}, (quot Ω α u : EReal)

/-- The domains: open, convex, bounded, nonempty. -/
structure Dom (Ω : Set ℂ) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  bounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty

/-- `m(α)`, the infimum of `F(Ω;α)` over convex domains. -/
noncomputable def m (α : ℝ) : EReal := ⨅ Ω : {Ω : Set ℂ // Dom Ω}, FE Ω α

/-- The conjecture at one value of `α`. -/
def DiscMinimises (α : ℝ) : Prop := ∀ Ω, Dom Ω → FE (ball 0 1) α ≤ FE Ω α

/-- The open triangle with vertices `0`, `1 ± h i`. -/
def tri (h : ℝ) : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im| < h * z.re}

/-- Section 1.1, both with the real infimum of `Alpha1.lean` and with the extended one. -/
def Section11 : Prop := ∀ α : ℝ, 0 < α → α < 4 * π / 3 →
  (∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ F (tri h) α < F (ball 0 1) α ∧
    FE (tri h) α < FE (ball 0 1) α) ∧ ¬ DiscMinimises α

/-- Theorem 1. -/
def Theorem1 : Prop := ∀ α : ℝ, α < 0 → m α = ⊥ ∧
  Dom (tri (|α| / (12 + 4 * |α|))) ∧
  FE (tri (|α| / (12 + 4 * |α|))) α < FE (ball 0 1) α

/-- Bessel function `J₁`, by its power series. -/
noncomputable def J1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k / ((k ! : ℝ) * ((k + 1)! : ℝ)) * (x / 2) ^ (2 * k + 1)

/-- `j` is the first positive zero of `f`. -/
def IsFirstPosZero (f : ℝ → ℝ) (j : ℝ) : Prop := 0 < j ∧ f j = 0 ∧ ∀ x, 0 < x → x < j → f x ≠ 0

/-- Theorem 2, with `α* = 2π j'²` and `j'` the first positive zero of `J₁'`. -/
def Theorem2 : Prop := ∃ j : ℝ, IsFirstPosZero (deriv J1) j ∧ ∀ α : ℝ, 0 < α →
  m α ≤ ((α / 2 : ℝ) : EReal) ∧
  (((α / 2 : ℝ) : EReal) < FE (ball 0 1) α ↔ α < 2 * π * j ^ 2) ∧
  (α < 2 * π * j ^ 2 → ¬ DiscMinimises α)

/-! Sanity checks. -/

lemma dom_ball : Dom (ball 0 1) :=
  ⟨isOpen_ball, convex_ball 0 1, isBounded_ball, ⟨0, by simp⟩⟩

/-- When the quotients are bounded below, `FE` is the real number `F` of `Alpha1.lean`. -/
lemma FE_eq_F {Ω : Set ℂ} {α c : ℝ} (hne : ∃ u, Adm Ω u)
    (hb : ∀ u, Adm Ω u → c ≤ energy Ω (α / perimeter Ω) u / ∫ z in Ω, u z ^ 2) :
    FE Ω α = (F Ω α : EReal) := by
  have hA : 0 ≤ area Ω := ENNReal.toReal_nonneg
  have : Nonempty {u : ℂ → ℝ // Adm Ω u} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hbd : BddBelow (range fun u : {u : ℂ → ℝ // Adm Ω u} =>
      energy Ω (α / perimeter Ω) u.1 / ∫ z in Ω, u.1 z ^ 2) := ⟨c, by
    rintro _ ⟨u, rfl⟩; exact hb u.1 u.2⟩
  have e : robinEigenvalue Ω (α / perimeter Ω) = ⨅ u : {u : ℂ → ℝ // Adm Ω u},
      energy Ω (α / perimeter Ω) u.1 / ∫ z in Ω, u.1 z ^ 2 := by
    rw [robinEigenvalue, iInf]; congr 1; ext q; constructor
    · rintro ⟨u, h1, h2, rfl⟩; exact ⟨⟨u, h1, h2⟩, rfl⟩
    · rintro ⟨⟨u, h1, h2⟩, rfl⟩; exact ⟨u, h1, h2, rfl⟩
  have e2 : F Ω α = ⨅ u : {u : ℂ → ℝ // Adm Ω u}, quot Ω α u.1 := by
    rw [F, e, Real.mul_iInf_of_nonneg hA]; rfl
  have hbd2 : BddBelow (range fun u : {u : ℂ → ℝ // Adm Ω u} => quot Ω α u.1) :=
    ⟨area Ω * c, by rintro _ ⟨u, rfl⟩; exact mul_le_mul_of_nonneg_left (hb u.1 u.2) hA⟩
  rw [e2]
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_)
    (le_iInf fun u => EReal.coe_le_coe_iff.2 (ciInf_le hbd2 u))
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (EReal.coe_lt_coe_iff.1 hz)
  exact (iInf_le _ u).trans (EReal.coe_le_coe_iff.2 hu.le)

/-- For `α ≥ 0` no junk value occurs. -/
lemma FE_eq_F_of_nonneg {Ω : Set ℂ} {α : ℝ} (hne : ∃ u, Adm Ω u) (ha : 0 ≤ α) :
    FE Ω α = (F Ω α : EReal) :=
  FE_eq_F (c := 0) hne fun _ hu => div_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (div_nonneg ha ENNReal.toReal_nonneg) (integral_nonneg fun _ => sq_nonneg _))) hu.2.le

end RobinDisc
