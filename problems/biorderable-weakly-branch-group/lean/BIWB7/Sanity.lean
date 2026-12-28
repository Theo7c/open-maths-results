import BIWB7.Final

/-! Sanity checks on the definitions of `Defs.lean`. -/
namespace BIWB7

variable {d : ℕ → ℕ}

theorem level_zero_unique (v w : Vertex d) (hv : v.level = 0) (hw : w.level = 0) : v = w := by
  obtain ⟨n, u⟩ := v
  obtain ⟨m, u'⟩ := w
  change n = 0 at hv
  change m = 0 at hw
  subst hv; subst hw
  congr 1
  funext i
  exact i.elim0

theorem level_parent (v : Vertex d) : v.parent.level = v.level - 1 := by
  obtain ⟨n, u⟩ := v
  cases n <;> rfl

/-- Elements of `AutT` fix the root. -/
theorem autT_root (f : AutT d) (v : Vertex d) (hv : v.level = 0) :
    ((f : Equiv.Perm (Vertex d)) v).level = 0 := by
  have h1 : v.parent = v := level_zero_unique _ _ (by rw [level_parent, hv]) hv
  have h2 := f.2 v
  rw [h1] at h2
  have h3 := congrArg Vertex.level h2
  rw [level_parent] at h3
  omega

/-- Elements of `AutT` preserve levels. -/
theorem autT_level (f : AutT d) (v : Vertex d) :
    ((f : Equiv.Perm (Vertex d)) v).level = v.level := by
  suffices H : ∀ n (v : Vertex d), v.level = n → ((f : Equiv.Perm (Vertex d)) v).level = n from
    H _ v rfl
  intro n
  induction n with
  | zero => exact fun v hv => autT_root f v hv
  | succ n ih =>
    intro v hv
    have h1 : v.parent.level = n := by rw [level_parent, hv]; rfl
    have h2 := congrArg Vertex.level (f.2 v)
    rw [ih _ h1, level_parent] at h2
    by_cases h0 : ((f : Equiv.Perm (Vertex d)) v).level = 0
    · have h3 := autT_root f⁻¹ _ h0
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h3
      omega
    · omega

/-- The trivial subgroup is not level-transitive. -/
theorem not_levelTransitive_bot (h : 2 ≤ d 0) : ¬ LevelTransitive (⊥ : Subgroup (AutT d)) := by
  intro ht
  have h0 : ∀ i : Fin 1, 1 < d i := fun i => by
    have : (i : ℕ) = 0 := by omega
    rw [this]; omega
  obtain ⟨g, hg, he⟩ := ht ⟨1, fun i => ⟨0, by have := h0 i; omega⟩⟩ ⟨1, fun i => ⟨1, h0 i⟩⟩ rfl
  rw [Subgroup.mem_bot] at hg
  subst hg
  change (⟨1, _⟩ : Vertex d) = ⟨1, _⟩ at he
  injection he with _ he
  have := congrArg Fin.val (congrFun (eq_of_heq (heq_of_eq he)) 0)
  exact Nat.zero_ne_one this

/-- A coordinatewise permutation of rays is a tree automorphism. -/
def coordwise (σ : ∀ i, Equiv.Perm (Fin (d i))) : A d :=
  ⟨Equiv.piCongrRight σ, fun n x y => by
    constructor
    · exact fun h i hi => (σ i).injective (h i hi)
    · exact fun h i hi => congrArg (σ i) (h i hi)⟩

/-- The full group is level-transitive. -/
theorem levelTransitive_top (hd : ∀ n, 2 ≤ d n) : LevelTransitive (⊤ : Subgroup (AutT d)) := by
  intro p q hpq
  obtain ⟨n, u⟩ := p
  obtain ⟨m, u'⟩ := q
  change n = m at hpq
  subst hpq
  refine ⟨β hd (coordwise fun i => Equiv.swap (ext0 hd u i) (ext0 hd u' i)), trivial, ?_⟩
  rw [← vert_ext0 hd ⟨n, u⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
  refine vert_eq_iff.2 fun i _ => ?_
  exact Equiv.swap_apply_left _ _

theorem biorderable_int : Biorderable (Multiplicative ℤ) :=
  ⟨inferInstance, fun _ _ c h => ⟨mul_lt_mul_right h c, mul_lt_mul_left h c⟩⟩

theorem not_biorderable_of_involution {G : Type*} [Group G] (g : G) (h1 : g ≠ 1)
    (h2 : g ^ 2 = 1) : ¬ Biorderable G := by
  rintro ⟨L, hL⟩
  rw [pow_two] at h2
  rcases lt_or_gt_of_ne h1 with h | h
  · have := (hL g 1 g h).1
    rw [h2, mul_one] at this
    exact lt_asymm h this
  · have := (hL 1 g g h).1
    rw [h2, mul_one] at this
    exact lt_asymm h this

end BIWB7

#print axioms BIWB7.levelTransitive_top
#print axioms BIWB7.not_biorderable_of_involution
