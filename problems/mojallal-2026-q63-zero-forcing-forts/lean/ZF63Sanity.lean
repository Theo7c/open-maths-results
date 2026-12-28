/- Sanity checks (not used by the main theorem). -/
import ZF63Basic

namespace ZF63

theorem univ_fort' {n} (G : Graph n) (v : Fin n) : IsFort G (fun _ => true) :=
  ⟨⟨v, rfl⟩, fun _ h => by cases h⟩

/-! ## Sanity checks of the definitions on small graphs -/

/-- The parameter values are unique, so "`IsZ G k`" etc. really define numbers. -/
theorem IsZ.unique {n} {G : Graph n} {a b} (h : IsZ G a) (h' : IsZ G b) : a = b := by
  obtain ⟨⟨S, hS, rfl⟩, h1⟩ := h
  obtain ⟨⟨S', hS', rfl⟩, h2⟩ := h'
  exact Nat.le_antisymm (h1 _ hS') (h2 _ hS)

theorem IsFortNumber.unique {n} {G : Graph n} {a b} (h : IsFortNumber G a)
    (h' : IsFortNumber G b) : a = b := Nat.le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem IsZStar.unique {n} {G : Graph n} {a b : Rat} (h : IsZStar Rat G a)
    (h' : IsZStar Rat G b) : a = b := by
  obtain ⟨⟨w, hw, rfl⟩, h1⟩ := h
  obtain ⟨⟨w', hw', rfl⟩, h2⟩ := h'
  exact Rat.le_antisymm (h1 _ hw') (h2 _ hw)

/-- Triangle: ft = 1, Z* = 3/2, Z = 2, as in the source's formula for complete graphs. -/
def K3 : Graph 3 := ⟨fun u v => u != v, by decide, by decide⟩

theorem vset3 (F : VSet 3) : F = fun v => if v = 0 then F 0 else if v = 1 then F 1 else F 2 := by
  funext v; revert v
  generalize ha : F 0 = a; generalize hb : F 1 = b; generalize hc : F 2 = c
  intro v
  match v with
  | 0 => simpa using ha
  | 1 => simpa using hb
  | 2 => simpa using hc

instance {n} (G : Graph n) (F : VSet n) : Decidable (IsFort G F) := by
  unfold IsFort; infer_instance

/-- The forts of the triangle are exactly the sets with at least two vertices. -/
theorem K3_forts (F : VSet 3) : IsFort K3 F ↔ 2 ≤ card F := by
  rw [vset3 F]
  generalize F 0 = a; generalize F 1 = b; generalize F 2 = c
  revert a b c; decide

theorem K3_ft : IsFortNumber K3 1 := by
  constructor
  · refine ⟨fun _ _ => true, fun _ => univ_fort' K3 0, ?_⟩
    intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨f, hf, hd⟩
    apply Classical.byContradiction
    intro hm
    have h1 := (K3_forts _).1 (hf ⟨0, by omega⟩)
    have h2 := (K3_forts _).1 (hf ⟨1, by omega⟩)
    have h3 := hd ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    revert h1 h2 h3
    generalize f ⟨0, _⟩ = A; generalize f ⟨1, _⟩ = B
    rw [vset3 A, vset3 B]
    generalize A 0 = a; generalize A 1 = b; generalize A 2 = c
    generalize B 0 = d; generalize B 1 = e; generalize B 2 = g
    revert a b c d e g; decide

theorem K3_zstar : IsZStar Rat K3 (3 / 2) := by
  constructor
  · refine ⟨fun _ => 1 / 2, ⟨fun _ => (by decide +kernel : (0 : Rat) ≤ 1 / 2), ?_⟩, by decide +kernel⟩
    intro F hF
    have := (K3_forts F).1 hF
    rw [vset3 F] at this ⊢
    revert this
    generalize F 0 = a; generalize F 1 = b; generalize F 2 = c
    revert a b c; decide +kernel
  · intro w hw
    have := weak_duality K3 w hw
      [(fun v => v != 0, 1), (fun v => v != 1, 1), (fun v => v != 2, 1)] (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> decide) 2 (by decide)
    have e : packTotal [((fun v => v != 0 : VSet 3), 1), (fun v => v != 1, 1),
      (fun v => v != 2, 1)] = 3 := rfl
    rw [e] at this
    grind

theorem K3_z : IsZ K3 2 := by
  constructor
  · refine ⟨fun v => v != 2, ?_, by decide⟩
    have h0 : Filled K3 (fun v => v != 2) 0 := .init 0 (by decide)
    have h1 : Filled K3 (fun v => v != 2) 1 := .init 1 (by decide)
    intro v
    match v with
    | 0 => exact h0
    | 1 => exact h1
    | 2 =>
      refine .force 0 2 h0 (by decide) ?_
      intro u hu hne
      match u with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact absurd rfl hne
  · intro S hS
    have h := fun F hF => meets_fort K3 S F hS hF
    have h1 := h (fun v => v != 0) (by decide)
    have h2 := h (fun v => v != 1) (by decide)
    have h3 := h (fun v => v != 2) (by decide)
    revert h1 h2 h3
    rw [vset3 S]
    generalize S 0 = a; generalize S 1 = b; generalize S 2 = c
    revert a b c; decide

/-- Two isolated vertices: two disjoint forts, so `HasDisjointForts` is not stuck at 1. -/
theorem E2_two_forts : HasDisjointForts (⟨fun _ _ => false, by decide, by decide⟩ : Graph 2) 2 :=
  ⟨fun i v => i == v, by decide, by decide⟩

end ZF63

#print axioms ZF63.K3_zstar
#print axioms ZF63.K3_z
#print axioms ZF63.K3_ft
