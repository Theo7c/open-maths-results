import BIWB7.Basic
import BIWB7.Defs

/-! The bridge from the ray model `A d` to the tree automorphisms `AutT d`. -/
namespace BIWB7

variable {d : ℕ → ℕ}

/-- Extend a vertex to a ray by zeros. -/
def ext0 (hd : ∀ n, 2 ≤ d n) {n : ℕ} (u : (i : Fin n) → Fin (d i)) : X d :=
  fun i => if h : i < n then u ⟨i, h⟩ else ⟨0, lt_of_lt_of_le two_pos (hd i)⟩

theorem ext0_of_lt (hd : ∀ n, 2 ≤ d n) {n i : ℕ} (u : (i : Fin n) → Fin (d i)) (h : i < n) :
    ext0 hd u i = u ⟨i, h⟩ := dif_pos h

theorem pref_ext0 (hd : ∀ n, 2 ≤ d n) (n : ℕ) (x : X d) :
    Pref n (ext0 hd (n := n) fun i => x i) x := fun _ hi => ext0_of_lt hd _ hi

/-- The vertex of level `n` on the ray `x`. -/
def vert (x : X d) (n : ℕ) : Vertex d := ⟨n, fun i => x i⟩

theorem vert_eq_iff {x y : X d} {n : ℕ} : vert x n = vert y n ↔ Pref n x y := by
  unfold vert
  constructor
  · intro h i hi
    injection h with _ h
    exact congrFun h ⟨i, hi⟩
  · intro h
    congr 1
    funext i
    exact h i i.2

theorem vert_ext0 (hd : ∀ n, 2 ≤ d n) (w : Vertex d) : vert (ext0 hd w.2) w.1 = w := by
  obtain ⟨n, u⟩ := w
  unfold vert
  congr 1
  funext i
  exact ext0_of_lt hd u i.2

theorem parent_vert (x : X d) (n : ℕ) : (vert x (n + 1)).parent = vert x n := rfl

/-- The action on vertices. -/
def act (hd : ∀ n, 2 ≤ d n) (g : A d) (w : Vertex d) : Vertex d := vert (g (ext0 hd w.2)) w.1

theorem act_vert (hd : ∀ n, 2 ≤ d n) (g : A d) (x : X d) (n : ℕ) :
    act hd g (vert x n) = vert (g x) n :=
  vert_eq_iff.2 ((app_pref g).2 (pref_ext0 hd n x))

theorem act_mul (hd : ∀ n, 2 ≤ d n) (g h : A d) (w : Vertex d) :
    act hd (g * h) w = act hd g (act hd h w) := by
  conv_rhs => rw [show act hd h w = vert (h (ext0 hd w.2)) w.1 from rfl, act_vert]
  rfl

theorem act_one (hd : ∀ n, 2 ≤ d n) (w : Vertex d) : act hd 1 w = w := vert_ext0 hd w

def perm (hd : ∀ n, 2 ≤ d n) (g : A d) : Equiv.Perm (Vertex d) where
  toFun := act hd g
  invFun := act hd g⁻¹
  left_inv w := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv w := by rw [← act_mul, mul_inv_cancel, act_one]

theorem perm_mem (hd : ∀ n, 2 ≤ d n) (g : A d) : perm hd g ∈ AutT d := by
  intro w
  change act hd g w.parent = (act hd g w).parent
  rw [← vert_ext0 hd w]
  generalize ext0 hd w.2 = x
  cases w.1 with
  | zero =>
    rw [show (vert x 0).parent = vert x 0 from rfl, act_vert]
    rfl
  | succ n => rw [parent_vert, act_vert, act_vert, parent_vert]

def β (hd : ∀ n, 2 ≤ d n) : A d →* AutT d where
  toFun g := ⟨perm hd g, perm_mem hd g⟩
  map_one' := Subtype.ext (Equiv.ext (act_one hd))
  map_mul' g h := Subtype.ext (Equiv.ext (act_mul hd g h))

theorem β_vert (hd : ∀ n, 2 ≤ d n) (g : A d) (x : X d) (n : ℕ) :
    (β hd g : Equiv.Perm (Vertex d)) (vert x n) = vert (g x) n := act_vert hd g x n

theorem β_injective (hd : ∀ n, 2 ≤ d n) : Function.Injective (β hd) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine A.ext fun x => Pref.eq fun n => ?_
  have := β_vert hd g x n
  rw [hg] at this
  exact vert_eq_iff.1 this.symm

end BIWB7
