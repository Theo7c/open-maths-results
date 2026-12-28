import ABSCEN.Defs

/-! Small known cases of the definitions. -/

namespace ABSCEN

theorem mem_absoluteCenter {H : Type*} [Group H] {h : H} :
    h ∈ absoluteCenter H ↔ ∀ α : H ≃* H, α h = h := Iff.rfl

/-- `L(H)` lies in the center. -/
theorem absoluteCenter_le_center (H : Type*) [Group H] :
    absoluteCenter H ≤ Subgroup.center H := by
  intro h hh
  rw [Subgroup.mem_center_iff]
  intro g
  have := hh (MulAut.conj g)
  rw [MulAut.conj_apply] at this
  exact mul_inv_eq_iff_eq_mul.mp this

/-- `L(C₂) = C₂`. -/
example : absoluteCenter (Multiplicative (ZMod 2)) = ⊤ := by
  rw [eq_top_iff]
  intro h _ α
  have h1 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  rcases h1 h with rfl | rfl
  · exact map_one α
  · rcases h1 (α (Multiplicative.ofAdd 1)) with h2 | h2
    · rw [← map_one α] at h2
      exact absurd (α.injective h2) (by decide)
    · exact h2

/-- `L(C₃) = 1`. -/
example : absoluteCenter (Multiplicative (ZMod 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  have h1 : h⁻¹ = h := hh (MulEquiv.inv _)
  have h2 : ∀ x : Multiplicative (ZMod 3), x⁻¹ = x → x = 1 := by decide
  exact h2 h h1

/-- `L(C₄)` has order 2: it is `{0, 2}`. -/
example (x : Multiplicative (ZMod 4)) :
    x ∈ absoluteCenter (Multiplicative (ZMod 4)) ↔ x ^ 2 = 1 := by
  constructor
  · intro hx
    have h1 : x⁻¹ = x := hx (MulEquiv.inv _)
    have h2 : ∀ x : Multiplicative (ZMod 4), x⁻¹ = x → x ^ 2 = 1 := by decide
    exact h2 x h1
  · intro hx α
    have h1 : ∀ y : Multiplicative (ZMod 4), y ^ 2 = 1 → y = 1 ∨ y = Multiplicative.ofAdd 2 := by
      decide
    rcases h1 x hx with rfl | rfl
    · exact map_one α
    · rcases h1 (α (Multiplicative.ofAdd 2)) (by rw [← map_pow, hx, map_one]) with h2 | h2
      · rw [← map_one α] at h2
        exact absurd (α.injective h2) (by decide)
      · exact h2

/-- `L(S₃) = 1`. -/
example : absoluteCenter (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  have h1 : ∀ g, g * h * g⁻¹ = h := fun g => hh (MulAut.conj g)
  have h2 : ∀ h : Equiv.Perm (Fin 3), (∀ g, g * h * g⁻¹ = h) → h = 1 := by decide
  exact h2 h h1

/-- The trivial group is completely `L`-realisable. -/
theorem trivial_realisable (G : Type) [Group G] [Subsingleton G] : IsCompletelyLRealisable G :=
  have key : ∀ (A B : Type) [Group A] [Group B] [Subsingleton A] [Subsingleton B],
      Nonempty (A ≃* B) := fun A B _ _ _ _ =>
    ⟨{ toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
       right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  ⟨G, inferInstance, inferInstance, key _ _, fun _ => ⟨⊥, key _ _⟩, fun _ => ⟨⊥, key _ _⟩⟩

/-- A nonabelian group is never realisable, so the predicate is not always true. -/
theorem comm_of_realisable (G : Type) [Group G] (h : IsCompletelyLRealisable G) (x y : G) :
    x * y = y * x := by
  obtain ⟨H, _, _, ⟨e⟩, -, -⟩ := h
  apply e.injective
  rw [map_mul, map_mul]
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp (absoluteCenter_le_center H (e y).2) (e x))

example : ¬ IsCompletelyLRealisable (Equiv.Perm (Fin 3)) := fun h =>
  absurd (comm_of_realisable _ h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- `C₂` does not realise itself completely through `H = C₂ × C₂`: there `L(H) = 1`. The witness matters. -/
example : absoluteCenter (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨a, b⟩ hh
  have h1 : (b, a) = (a, b) := hh MulEquiv.prodComm
  let s : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    { toFun := fun x => (x.1, x.1 * x.2), invFun := fun x => (x.1, x.1 * x.2)
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }
  have h2 : (a, a * b) = (a, b) := hh s
  have h3 : ∀ a b : Multiplicative (ZMod 2), (b, a) = (a, b) → (a, a * b) = (a, b) →
      (a, b) = 1 := by decide
  exact h3 a b h1 h2

end ABSCEN
