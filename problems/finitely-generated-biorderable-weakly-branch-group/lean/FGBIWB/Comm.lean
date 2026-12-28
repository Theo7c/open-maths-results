import FGBIWB.Odo

/-! # Commutators of maps that overlap in one place; infinite products with disjoint supports -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- If `f`, `g` agree with `α`, `α'` on `E` and have disjoint supports elsewhere, the commutators agree. -/
theorem comm_sets {f g α α' : A d} {E S1 S2 : Set (X d)}
    (hf : ∀ x, x ∉ E → x ∉ S1 → f x = x) (hg : ∀ x, x ∉ E → x ∉ S2 → g x = x)
    (hS : ∀ x, x ∈ S1 → x ∈ S2 → x ∈ E) (hα : ∀ x, x ∉ E → α x = x) (hα' : ∀ x, x ∉ E → α' x = x)
    (hfα : ∀ x ∈ E, f x = α x) (hgα : ∀ x ∈ E, g x = α' x) :
    f * g * f⁻¹ * g⁻¹ = α * α' * α⁻¹ * α'⁻¹ := by
  have pres : ∀ β : A d, (∀ x, x ∉ E → β x = x) → ∀ x ∈ E, β x ∈ E := by
    intro β hβ x hx
    by_contra h
    have := hβ _ h
    rw [app_inj] at this
    rw [this] at h; exact h hx
  have presi : ∀ β : A d, (∀ x, x ∉ E → β x = x) → ∀ x, x ∉ E → β⁻¹ x = x := by
    intro β hβ x hx
    rw [inv_app_eq, hβ x hx]
  have off : ∀ f α : A d, (∀ x, x ∉ E → α x = x) → (∀ x ∈ E, f x = α x) →
      ∀ x, x ∉ E → f x ∉ E := by
    intro f α hα hfα x hx h
    have h1 := pres α⁻¹ (presi α hα) _ h
    have h2 := hfα _ h1
    rw [app_inv_self, app_inj] at h2
    rw [h2] at h1; exact hx h1
  have stay : ∀ (f : A d) (S : Set (X d)), (∀ x, x ∉ E → x ∉ S → f x = x) → 
      (∀ x, x ∉ E → f x ∉ E) → ∀ x, x ∉ E → x ∈ S → f x ∈ S := by
    intro f S hf ho x hx hxS
    by_contra h
    have := hf _ (ho x hx) h
    rw [app_inj] at this
    rw [this] at h; exact h hxS
  have of := off f α hα hfα
  have og := off g α' hα' hgα
  have key : f * g = (α * α' * α⁻¹ * α'⁻¹) * (g * f) := by
    ext1 x
    by_cases hx : x ∈ E
    · have e1 : g x = α' x := hgα x hx
      have e2 : f x = α x := hfα x hx
      have h3 : (f * g) x = (α * α') x := by
        rw [mul_app, mul_app, e1, hfα _ (pres α' hα' x hx)]
      have h4 : (g * f) x = (α' * α) x := by
        rw [mul_app, mul_app, e2, hgα _ (pres α hα x hx)]
      rw [mul_app (α * α' * α⁻¹ * α'⁻¹), h3, h4, ← mul_app]
      congr 2; group
    · have h3 : f (g x) = g (f x) := by
        by_cases h1 : x ∈ S1
        · have h2 : x ∉ S2 := fun h => hx (hS x h1 h)
          have h5 := stay f S1 hf of x hx h1
          rw [hg x hx h2, hg _ (of x hx) fun h => of x hx (hS _ h5 h)]
        · rw [hf x hx h1]
          refine hf _ (og x hx) fun h => ?_
          by_cases h2 : x ∈ S2
          · exact og x hx (hS _ h (stay g S2 hg og x hx h2))
          · rw [hg x hx h2] at h; exact h1 h
      have hy : g (f x) ∉ E := og _ (of x hx)
      change f (g x) = α (α' (α⁻¹ (α'⁻¹ (g (f x)))))
      rw [presi α' hα' _ hy, presi α hα _ hy, hα' _ hy, hα _ hy, h3]
  calc f * g * f⁻¹ * g⁻¹ = (f * g) * (g * f)⁻¹ := by group
    _ = _ := by rw [key]; group

/-- An infinite product with pairwise disjoint supports acts on each piece like its factor. -/
theorem prod_lim (v : ℕ → X d) (l R : ℕ → ℕ) (a s : ℕ → A d) (ha : ∀ i, a i ∈ H (l i) (v i))
    (disj : ∀ i j x, i ≠ j → Pref (l i) (v i) x → ¬ Pref (l j) (v j) x) (s0 : s 0 = 1)
    (ss : ∀ i, s (i + 1) = s i * a i) (hR : ∀ i, i ≤ R i) (b : A d)
    (hb : ∀ i, AgreeTo (R i) (s i) b) :
    (∀ x, (∀ q, ¬ Pref (l q) (v q) x) → b x = x) ∧
      ∀ q x, Pref (l q) (v q) x → b x = a q x := by
  have h1 : ∀ j x, (∀ q < j, ¬ Pref (l q) (v q) x) → s j x = x := by
    intro j
    induction j with
    | zero => intro x _; rw [s0]; rfl
    | succ j ih =>
      intro x hx
      rw [ss, mul_app, ha j x (hx j j.lt_succ_self), ih x fun q hq => hx q (by omega)]
  have h2 : ∀ q x, Pref (l q) (v q) x → ∀ j, q + 1 ≤ j → s j x = a q x := by
    intro q x hx j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [ss, mul_app]
      have h3 : Pref (l q) (v q) (a q x) := by
        by_contra h
        have := ha q _ h
        rw [app_inj] at this
        rw [this] at h; exact h hx
      exact h1 q _ fun p hp => disj q p _ (by omega) h3
    | succ j hj ih => rw [ss, mul_app, ha j x (disj q j x (by omega) hx), ih]
  constructor
  · intro x hx
    refine (Pref.eq fun n => ?_)
    have := (hb n x).mono (hR n)
    rw [h1 n x fun q _ => hx q] at this
    exact this.symm
  · intro q x hx
    refine (Pref.eq fun n => ?_)
    have := (hb (max n (q + 1)) x).mono ((le_max_left n (q + 1)).trans (hR _))
    rw [h2 q x hx _ (le_max_right _ _)] at this
    exact this.symm

end FGBIWB
