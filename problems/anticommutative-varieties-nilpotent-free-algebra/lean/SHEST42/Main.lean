import SHEST42.Ops
import SHEST42.FreeVar

/-! The algebra `A = V0 × M` and the proof of Theorem A. -/
namespace SHEST42
universe u
open ExteriorAlgebra

/-- `V0 ⊕ M`, with product `(v,m)(v',m') = (0, R v' m - R v m')`. -/
def Alg (F : Type u) [Field F] (n : ℕ) : Type u := V0 F n × M0 F n

section
variable (F : Type u) [Field F] (n : ℕ)

noncomputable instance : AddCommGroup (Alg F n) := inferInstanceAs (AddCommGroup (V0 F n × M0 F n))
noncomputable instance : Module F (Alg F n) := inferInstanceAs (Module F (V0 F n × M0 F n))
noncomputable instance : Mul (Alg F n) := ⟨fun x y => (0, R F n y.1 x.2 - R F n x.1 y.2)⟩

variable {F n}
theorem mul_def' (x y : Alg F n) : x * y = ((0, R F n y.1 x.2 - R F n x.1 y.2) : V0 F n × M0 F n) := rfl
@[simp] theorem mul_fst (x y : Alg F n) : (x * y).1 = 0 := rfl
@[simp] theorem mul_snd (x y : Alg F n) : (x * y).2 = R F n y.1 x.2 - R F n x.1 y.2 := rfl
@[simp] theorem add_fst (x y : Alg F n) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem add_snd (x y : Alg F n) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem smul_fst (c : F) (x : Alg F n) : (c • x).1 = c • x.1 := rfl
@[simp] theorem smul_snd (c : F) (x : Alg F n) : (c • x).2 = c • x.2 := rfl
@[simp] theorem zero_fst : (0 : Alg F n).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : Alg F n).2 = 0 := rfl
theorem Alg.ext {x y : Alg F n} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

variable (F n)
noncomputable instance : NonUnitalNonAssocRing (Alg F n) :=
  { (inferInstance : AddCommGroup (Alg F n)), (inferInstance : Mul (Alg F n)) with
    left_distrib := fun a b c => Alg.ext (by simp) (by simp; abel)
    right_distrib := fun a b c => Alg.ext (by simp) (by simp; abel)
    zero_mul := fun a => Alg.ext rfl (by simp)
    mul_zero := fun a => Alg.ext rfl (by simp) }

instance : IsScalarTower F (Alg F n) (Alg F n) :=
  ⟨fun c x y => Alg.ext (by simp) (by simp [smul_sub])⟩
instance : SMulCommClass F (Alg F n) (Alg F n) :=
  ⟨fun c x y => Alg.ext (by simp) (by simp [smul_sub])⟩

instance : Module.Finite F (Alg F n) := by
  have : Module.Finite F (M0 F n) := Module.Finite.of_basis (Pi.basisFun F (Fin (n + 1))).ExteriorAlgebra
  exact inferInstanceAs (Module.Finite F (V0 F n × M0 F n))

variable {F n}
theorem sq_zero (x : Alg F n) : x * x = 0 := Alg.ext rfl (by simp)

/-- Products in the free algebra, evaluated where all `V0`-parts lie in `range f`. -/
theorem eval_prod (f : (Fin n → F) →ₗ[F] V0 F n) (v : ℕ → Alg F n) (hv : ∀ i, (v i).1 ∈ LinearMap.range f)
    {k : ℕ} {P : FreeNonUnitalNonAssocAlgebra F ℕ} (h : IsProd k P) :
    1 ≤ k ∧ (FreeNonUnitalNonAssocAlgebra.lift F v P).1 ∈ LinearMap.range f ∧
      (2 ≤ k → (FreeNonUnitalNonAssocAlgebra.lift F v P).1 = 0) ∧
      (FreeNonUnitalNonAssocAlgebra.lift F v P).2 ∈ K f (k - 1) := by
  induction h with
  | one P =>
    refine ⟨le_rfl, ?_, fun h => absurd h (by norm_num), Submodule.mem_top⟩
    let S : NonUnitalSubalgebra F (Alg F n) :=
      { carrier := {x | x.1 ∈ LinearMap.range f}
        add_mem' := fun {a b} ha hb => (LinearMap.range f).add_mem (x := a.1) (y := b.1) ha hb
        zero_mem' := zero_mem (LinearMap.range f)
        mul_mem' := fun {a b} _ _ => zero_mem (LinearMap.range f)
        smul_mem' := fun c x hx => Submodule.smul_mem (LinearMap.range f) c hx }
    let w : ℕ → S := fun i => ⟨v i, hv i⟩
    have := hom_lift (NonUnitalSubalgebraClass.subtype S) w P
    have h2 : FreeNonUnitalNonAssocAlgebra.lift F v P = (FreeNonUnitalNonAssocAlgebra.lift F w P : S).1 := this.symm
    rw [h2]
    exact (FreeNonUnitalNonAssocAlgebra.lift F w P).2
  | @mul a b x y _ _ h1 h2 =>
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    rw [map_mul]
    refine ⟨by omega, zero_mem _, fun _ => rfl, ?_⟩
    rw [mul_snd]
    apply sub_mem
    · rcases Nat.lt_or_ge b 2 with hb | hb
      · obtain rfl : b = 1 := by omega
        obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        exact Submodule.apply_mem_map₂ _ b2 a4
      · rw [b3 hb, map_zero]; exact zero_mem _
    · rcases Nat.lt_or_ge a 2 with ha | ha
      · obtain rfl : a = 1 := by omega
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        rw [show 1 + (c + 1) - 1 = c + 1 by omega]
        exact Submodule.apply_mem_map₂ _ a2 b4
      · rw [a3 ha, map_zero]; exact zero_mem _

theorem eval_zero {k : ℕ} (hk : 2 * n + 2 ≤ k) (v : Fin n → Alg F n) (P : FreeNonUnitalNonAssocAlgebra F ℕ)
    (h : IsProd k P) : FreeNonUnitalNonAssocAlgebra.lift F (ext0 v) P = 0 := by
  let f : (Fin n → F) →ₗ[F] V0 F n := Fintype.linearCombination F fun i => (v i).1
  have hv : ∀ i, (ext0 v i).1 ∈ LinearMap.range f := by
    intro i
    unfold ext0
    split_ifs with hi
    · exact ⟨Pi.single ⟨i, hi⟩ 1, by simp [f, Fintype.linearCombination_apply_single]⟩
    · exact zero_mem _
  obtain ⟨_, _, h1, h2⟩ := eval_prod f _ hv h
  rw [K_zero f _ (by omega), Submodule.mem_bot] at h2
  exact Alg.ext (h1 (by omega)) h2

/-- `1 e_1 e_2 ... ` (left-normed, cyclic). -/
noncomputable def z (F : Type u) [Field F] (n : ℕ) : ℕ → Alg F n
  | 0 => ((0, 1) : V0 F n × M0 F n)
  | k + 1 => z F n k * (show Alg F n from ((e F n k, 0) : V0 F n × M0 F n))

theorem z_isProd (k : ℕ) : IsProd (k + 1) (z F n k) := by
  induction k with
  | zero => exact .one _
  | succ k ih => exact .mul ih (.one _)

theorem z_succ (k : ℕ) : (z F n (k + 1)).2 = R F n (e F n k) (z F n k).2 := by
  rw [z, mul_snd]; simp

theorem z_good (hn : 1 ≤ n) (q : ℕ) :
    (z F n (q * (n + 1))).2 * ι F (e F n 0) = ι F (e F n 0) := by
  induction q with
  | zero => rw [zero_mul]; exact one_mul _
  | succ q ih =>
    have := cycle hn (fun r => (z F n (q * (n + 1) + r)).2)
      (fun r => by
        change (z F n (q * (n + 1) + r + 1)).2 = _
        rw [z_succ, e_add]) ih
    rw [Nat.succ_mul]; exact this

theorem z_ne (hn : 1 ≤ n) (k : ℕ) : z F n k ≠ 0 := by
  intro h
  have h1 : ∀ j, z F n (k + j) = 0 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => rw [← add_assoc, z, ih, zero_mul]
  have h2 := z_good (F := F) hn k
  rw [show k * (n + 1) = k + k * n by ring, h1, zero_snd, zero_mul] at h2
  exact ι_e_ne h2.symm

end

theorem theoremA : TheoremA.{u} := by
  intro F _ n hn
  refine ⟨Alg F n, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, sq_zero,
    exists_relFree F (Alg F n) n, ?_, ?_⟩
  · intro G _ _ _ _ x hx
    exact relFree_nilpotent hx fun v P hP => eval_zero (by omega) v P hP
  · intro h
    obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule F (Alg F n)).FG)
    obtain ⟨k, hk, hnil⟩ := h (Alg F n) (fun P hP => hP) ⟨S, by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ Submodule.span F (S : Set (Alg F n)) := by rw [hS]; trivial
      have : Submodule.span F (S : Set (Alg F n)) ≤ (NonUnitalAlgebra.adjoin F (S : Set (Alg F n))).toSubmodule :=
        Submodule.span_le.2 (NonUnitalAlgebra.subset_adjoin F)
      exact this ha⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact z_ne (by omega) j (hnil _ (z_isProd j))

end SHEST42

#print axioms SHEST42.theoremA
