import CSUBDIR.Defs

/-! Small cases: the definitions behave as intended. -/
namespace CSUBDIR

/-- `{0,1}` under multiplication is regular and not simple. -/
example : Regular (Fin 2) := by unfold Regular; decide
example : ¬ Simple (Fin 2) := by
  intro h
  have := h {0} ⟨0, rfl⟩ (by intro x hx s; simp only [Set.mem_singleton_iff] at *; subst hx; simp)
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := this ▸ Set.mem_univ _
  simp at h1

/-- `ℤ/4` under multiplication is not regular (`2` has no `y` with `2y2 = 2`). -/
example : ¬ Regular (ZMod 4) := by unfold Regular; decide

/-- A group is simple, a left group and a right group. -/
example (H : Type) [Group H] : Simple H := by
  intro I ⟨x, hx⟩ hI
  ext y; simpa using (hI x hx (y * x⁻¹)).1
example (H : Type) [Group H] : IsLeftGroup H ∧ IsRightGroup H :=
  ⟨⟨PUnit, H, inferInstance, inferInstance, fun _ _ => rfl,
      ⟨⟨⟨fun h => (⟨⟩, h), Prod.snd, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩⟩⟩,
   ⟨PUnit, H, inferInstance, inferInstance, fun _ _ => rfl,
      ⟨⟨⟨fun h => (⟨⟩, h), Prod.snd, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩⟩⟩⟩

/-- `{0,1}` under multiplication is not a left group. -/
example : ¬ IsLeftGroup (Fin 2) := by
  rintro ⟨L, H, _, _, hL, ⟨f⟩⟩
  have h01 : f 0 * f 1 = f 0 := by rw [← map_mul]; rfl
  have h10 : f 1 * f 0 = f 0 := by rw [← map_mul]; rfl
  have h2 : (f 0).2 = 1 := by
    have h00 : f 0 * f 0 = f 0 := by rw [← map_mul]; rfl
    simpa using congrArg Prod.snd h00
  have h3 : (f 1).2 = 1 := by simpa [h2] using congrArg Prod.snd h01
  have h4 : (f 1).1 = (f 0).1 := by simpa [hL] using congrArg Prod.fst h10
  exact absurd (f.injective (Prod.ext h4 (h3.trans h2.symm))) (by decide)

/-- With `S` trivial, the only subdirect product is everything. -/
example (C : Type) [Mul C] (P : SP C PUnit) : P.1 = ⊤ := by
  ext ⟨c, s⟩; obtain ⟨t, ht⟩ := P.2.1 c; simpa using ht

/-- The diagonal is a proper subdirect product in `S × S`. -/
example (S : Type) [Semigroup S] :
    IsSubdirect (⟨{p : S × S | p.1 = p.2}, by
      rintro ⟨a, b⟩ ⟨c, d⟩ h h'; simp_all⟩ : Subsemigroup (S × S)) :=
  ⟨fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

/-- `ℕ²` is finitely generated as a semigroup, so condition 2 of Theorem B covers it. -/
theorem fg_nat2 : SemigroupFG (Multiplicative (ℕ × ℕ)) := by
  refine ⟨{Multiplicative.ofAdd (0,0), Multiplicative.ofAdd (1,0), Multiplicative.ofAdd (0,1)},
    by simp, ?_⟩
  rw [eq_top_iff]
  rintro x -
  set T := Subsemigroup.closure ({Multiplicative.ofAdd ((0,0) : ℕ × ℕ), Multiplicative.ofAdd (1,0),
    Multiplicative.ofAdd (0,1)} : Set (Multiplicative (ℕ × ℕ)))
  have h0 : Multiplicative.ofAdd ((0,0) : ℕ × ℕ) ∈ T := Subsemigroup.subset_closure (by simp)
  have h1 : Multiplicative.ofAdd ((1,0) : ℕ × ℕ) ∈ T := Subsemigroup.subset_closure (by simp)
  have h2 : Multiplicative.ofAdd ((0,1) : ℕ × ℕ) ∈ T := Subsemigroup.subset_closure (by simp)
  have key : ∀ a b : ℕ, Multiplicative.ofAdd ((a,b) : ℕ × ℕ) ∈ T := by
    intro a b
    induction a with
    | zero => induction b with
      | zero => exact h0
      | succ b ih => simpa [← ofAdd_add] using T.mul_mem ih h2
    | succ a ih => simpa [← ofAdd_add] using T.mul_mem ih h1
  exact key x.toAdd.1 x.toAdd.2

example : Module.finrank ℤ (Additive (Multiplicative (ℤ × ℤ))) = 2 := by
  have : Module.finrank ℤ (ℤ × ℤ) = 2 := by simp
  exact this

end CSUBDIR
