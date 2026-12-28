import UNIONSG.Dickson

/-! # Step 1: the extension lemma
A colouring `c : W → Option Q` with `Q` finite; `c w ≠ none` means that `w` lies in the ideal. -/

namespace UNIONSG
universe u v

theorem finite_monoid_down {W : Type u} [Monoid W] {T : Type v} [Monoid T] [Finite T] (f : W →* T)
    {x y : W} (h : f x ≠ f y) :
    ∃ (T : Type) (_ : Monoid T) (_ : Finite T) (f : W →* T), f x ≠ f y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  obtain ⟨T', ⟨e'⟩, hT'⟩ : ∃ T' : Type, Nonempty (T' ≃ T) ∧ Finite T' :=
    ⟨Fin n, ⟨e.symm⟩, inferInstance⟩
  let _ : Monoid T' := e'.monoid
  let g : T' ≃* T := { e' with map_mul' := fun a b => e'.apply_symm_apply _ }
  exact ⟨T', inferInstance, hT', g.symm.toMonoidHom.comp f,
    fun hh => h (g.symm.injective hh)⟩

theorem ext_sep {W : Type u} [Monoid W] (hW : Covered W) {Q : Type v} [Finite Q]
    (c : W → Option Q) (h2 : ∀ u s, c u ≠ none → c (u * s) ≠ none)
    (h3 : ∀ u v s, c u = c v → c u ≠ none → c (s * u) = c (s * v)) {x y : W} (hxy : c x ≠ c y) :
    ∃ (T : Type) (_ : Monoid T) (_ : Finite T) (f : W →* T), f x ≠ f y := by
  classical
  obtain ⟨r, hpre, hr, hd⟩ := hW.rel
  obtain ⟨F, hF, hF'⟩ := wqo_basis (hr.prod hr) {p : W × W | c (p.1 * p.2) ≠ none}
  let rep : Option Q → W := fun q => if h : ∃ w, c w = q then h.choose else 1
  have hrep : ∀ w, c (rep (c w)) = c w := by
    intro w
    have h : ∃ w', c w' = c w := ⟨w, rfl⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let D : W → F → Option (Option Q → Option Q) := fun a e =>
    if h : ∃ d, a = d * e.1.1 then some fun q => c (h.choose * rep q) else none
  have hD : ∀ (a : W) (e : F) (u : W), (∃ d, a = d * e.1.1) → c (e.1.1 * u) ≠ none →
      ∃ g, D a e = some g ∧ c (a * u) = g (c (e.1.1 * u)) := by
    intro a e u h hu
    refine ⟨_, dite_eq_left h, ?_⟩
    have := h3 (rep (c (e.1.1 * u))) (e.1.1 * u) h.choose (hrep _) (by rwa [hrep])
    rw [this, ← mul_assoc, ← h.choose_spec]
  have key : ∀ a a', D a = D a' → ∀ b, c (a * b) ≠ none → c (a * b) = c (a' * b) := by
    intro a a' haa b hab
    obtain ⟨e, he, ⟨hr1, hr2⟩⟩ := hF' (a, b) hab
    obtain ⟨d, hd1, -⟩ := hd _ _ hr1
    obtain ⟨b', -, hb'⟩ := hd _ _ hr2
    have hu : c (e.1 * b) ≠ none := by
      change b = e.2 * b' at hb'
      rw [hb', ← mul_assoc]; exact h2 _ _ (hF e he)
    obtain ⟨g, hg, hg'⟩ := hD a ⟨e, he⟩ b ⟨d, hd1⟩ hu
    have ha' : ∃ d, a' = d * e.1 := by
      by_contra hn
      have : D a' ⟨e, he⟩ = none := dite_eq_right hn
      rw [← haa, hg] at this
      exact absurd this (Option.some_ne_none _)
    obtain ⟨g', hg1, hg2⟩ := hD a' ⟨e, he⟩ b ha' hu
    rw [← haa, hg] at hg1
    rw [hg', hg2, Option.some.inj hg1]
  let Φ : W → W → Option Q := fun u s => c (u * s)
  have hΦ : ∀ a a', D a = D a' → Φ a = Φ a' := by
    intro a a' h
    funext b
    change c (a * b) = c (a' * b)
    by_cases h' : c (a * b) = none
    · by_contra hne
      exact hne (key a' a h.symm b fun h'' => hne (h'.trans h''.symm)).symm
    · exact key a a' h b h'
  have hfin : Finite (Set.range Φ) := by
    refine Finite.of_injective (fun φ : Set.range Φ => D φ.2.choose) fun φ ψ h => ?_
    apply Subtype.ext
    rw [← φ.2.choose_spec, ← ψ.2.choose_spec]
    exact hΦ _ _ h
  let act : W → Function.End (Set.range Φ) := fun z φ =>
    ⟨fun s => φ.1 (z * s), by
      obtain ⟨u, hu⟩ := φ.2
      refine ⟨u * z, ?_⟩
      funext s
      rw [← hu]
      exact congrArg c (mul_assoc _ _ _)⟩
  have hfin2 : Finite (Function.End (Set.range Φ)) :=
    inferInstanceAs (Finite (Set.range Φ → Set.range Φ))
  have hfin3 : Finite (Function.End (Set.range Φ))ᵐᵒᵖ :=
    Finite.of_equiv _ MulOpposite.opEquiv
  let f : W →* (Function.End (Set.range Φ))ᵐᵒᵖ :=
    { toFun := fun z => MulOpposite.op (act z)
      map_one' := by
        apply MulOpposite.unop_injective
        funext φ
        apply Subtype.ext
        funext s
        exact congrArg φ.1 (one_mul s)
      map_mul' := fun z w => by
        apply MulOpposite.unop_injective
        funext φ
        apply Subtype.ext
        funext s
        exact congrArg φ.1 (mul_assoc z w s) }
  refine finite_monoid_down f fun h => hxy ?_
  have h4 := congrFun (MulOpposite.op_injective h) ⟨Φ 1, 1, rfl⟩
  have h5 : c (1 * (x * 1)) = c (1 * (y * 1)) := congrFun (congrArg Subtype.val h4) 1
  simpa using h5

end UNIONSG
