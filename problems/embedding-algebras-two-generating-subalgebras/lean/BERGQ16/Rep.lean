import BERGQ16.Commutator

/-! # Triangular representations of the degenerate algebras
One representation covers both types (S) (`α = β`) and (Tr) (`α ≠ β`) of `paper-proof.md`, Lemma 1.1. -/
namespace BERGQ16
open scoped TensorProduct
universe u
variable {k : Type u} [Field k]

/-- An injective linear map given on a subspace `W` of `N` extends to `N`, after enlarging the algebra. -/
theorem exists_extend {W N T : Type u} [AddCommGroup W] [Module k W] [AddCommGroup N] [Module k N]
    [Ring T] [Algebra k T] [Nontrivial T] (i : W →ₗ[k] N) (hi : Function.Injective i)
    (μ₁ : W →ₗ[k] T) (hμ₁ : Function.Injective μ₁) :
    ∃ (T' : Type u) (_ : Ring T') (_ : Algebra k T') (j : T →ₐ[k] T') (μ : N →ₗ[k] T'),
      Function.Injective j ∧ Function.Injective μ ∧ ∀ w, μ (i w) = j (μ₁ w) := by
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hp' : ∀ w, p (i w) = w := fun w => LinearMap.congr_fun hp w
  let j : T →ₐ[k] T ⊗[k] TensorAlgebra k N := Algebra.TensorProduct.includeLeft
  let j₂ : TensorAlgebra k N →ₐ[k] T ⊗[k] TensorAlgebra k N := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap k (TensorAlgebra k N)).injective
  have hj₂ : Function.Injective j₂ := Algebra.TensorProduct.includeRight_injective (algebraMap k T).injective
  let r : T ⊗[k] TensorAlgebra k N →ₐ[k] T :=
    (Algebra.TensorProduct.rid k k T).toAlgHom.comp
      (Algebra.TensorProduct.map (.id k T) TensorAlgebra.algebraMapInv)
  have hr : ∀ x, r (j x) = x := fun x => by simp [r, j]
  have hr₂ : ∀ n, r (j₂ (TensorAlgebra.ι k n)) = 0 := fun n => by
    simp [r, j₂, TensorAlgebra.algebraMapInv]
  let μ : N →ₗ[k] T ⊗[k] TensorAlgebra k N :=
    j.toLinearMap ∘ₗ μ₁ ∘ₗ p + j₂.toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ (LinearMap.id - i ∘ₗ p)
  have hμ : ∀ n, μ n = j (μ₁ (p n)) + j₂ (TensorAlgebra.ι k (n - i (p n))) := fun n => rfl
  refine ⟨_, inferInstance, inferInstance, j, μ, hj, ?_, fun w => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro n hn
    rw [hμ] at hn
    have h1 : p n = 0 := by
      have := congrArg r hn
      rw [map_add, hr, hr₂, add_zero, map_zero] at this
      exact hμ₁ (by rw [this, map_zero])
    rw [h1, map_zero, map_zero, zero_add, map_zero, sub_zero] at hn
    exact (TensorAlgebra.ι_eq_zero_iff k n).1 (hj₂ (by rw [hn, map_zero]))
  · rw [hμ, hp', sub_self, map_zero, map_zero, add_zero]

/-- The normal form of a degenerate product: `(u - α u)(v - β v) = 0`. -/
def IsDeg {A : Type u} [Ring A] [Algebra k A] (α β : A →ₗ[k] k) : Prop :=
  α 1 = 1 ∧ β 1 = 1 ∧ ∀ u v, u * v = α u • v + β v • u - (α u * β v) • (1 : A)

section
variable {A T : Type u} [Ring A] [Algebra k A] [Ring T] [Algebra k T] {α β : A →ₗ[k] k}

theorem IsDeg.map_mul_left (h : IsDeg α β) (u v : A) : α (u * v) = α u * α v := by
  rw [h.2.2 u v]; simp [h.1]; ring
theorem IsDeg.map_mul_right (h : IsDeg α β) (u v : A) : β (u * v) = β u * β v := by
  rw [h.2.2 u v]; simp [h.2.1]; ring

/-- `a ↦ [[α a, ν a], [0, β a]]`. -/
def triRep (h : IsDeg α β) (ν : A →ₗ[k] T) (hν : ν 1 = 0) : A →ₐ[k] Matrix (Fin 2) (Fin 2) T :=
  AlgHom.ofLinearMap
    { toFun := fun a => !![α a • 1, ν a; 0, β a • 1]
      map_add' := fun x y => by ext i j; fin_cases i <;> fin_cases j <;> simp [add_smul]
      map_smul' := fun c x => by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_smul] }
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, hν])
    (fun x y => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h.map_mul_left, h.map_mul_right, smul_smul]
      rw [h.2.2 x y]; simp [hν])

theorem triRep_apply (h : IsDeg α β) (ν : A →ₗ[k] T) (hν : ν 1 = 0) (a : A) :
    triRep h ν hν a = !![α a • 1, ν a; 0, β a • 1] := rfl

/-- The square-zero part. -/
def nil (α β : A →ₗ[k] k) : Submodule k A := LinearMap.ker α ⊓ LinearMap.ker β

theorem mem_nil {n : A} : n ∈ nil α β ↔ α n = 0 ∧ β n = 0 := by simp [nil]

theorem triRep_injective [Nontrivial T] (h : IsDeg α β) (ν : A →ₗ[k] T) (hν : ν 1 = 0)
    (hi : ∀ n ∈ nil α β, ν n = 0 → n = 0) : Function.Injective (triRep h ν hν) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [triRep_apply] at ha
  have h1 : α a • (1 : T) = 0 := congrFun (congrFun ha 0) 0
  have h2 : ν a = 0 := congrFun (congrFun ha 0) 1
  have h3 : β a • (1 : T) = 0 := congrFun (congrFun ha 1) 1
  exact hi a (mem_nil.2 ⟨(smul_eq_zero.1 h1).resolve_right one_ne_zero,
    (smul_eq_zero.1 h3).resolve_right one_ne_zero⟩) h2

/-- A linear map on the square-zero part extends to `A`, vanishing at `1` and at an idempotent `e`. -/
theorem exists_nu (h : IsDeg α β) (μ : nil α β →ₗ[k] T) :
    ∃ (ν : A →ₗ[k] T) (e : A), ν 1 = 0 ∧ (∀ n : nil α β, ν n = μ n) ∧ ν e = 0 ∧ β e = 0 ∧
      (α ≠ β → α e = 1) := by
  obtain ⟨e, he1, he2, he3, he4⟩ : ∃ e : A, β e = 0 ∧ (∀ a, (α a - β a) * α e = α a - β a) ∧
      (α ≠ β → α e = 1) ∧ (α = β → e = 0) := by
    by_cases hab : α = β
    · exact ⟨0, map_zero _, fun a => by simp [hab], fun h => (h hab).elim, fun _ => rfl⟩
    · obtain ⟨a, ha⟩ : ∃ a, α a ≠ β a := by
        by_contra hc; push Not at hc; exact hab (LinearMap.ext hc)
      have ha' : α a - β a ≠ 0 := sub_ne_zero.2 ha
      have : α ((α a - β a)⁻¹ • (a - β a • 1)) = 1 := by
        simp [h.1]; exact inv_mul_cancel₀ ha'
      exact ⟨(α a - β a)⁻¹ • (a - β a • 1), by simp [h.2.1], fun b => by rw [this, mul_one], fun _ => this,
        fun h => (hab h).elim⟩
  let q : A →ₗ[k] A := LinearMap.id - β.smulRight 1 - (α - β).smulRight e
  have hq : ∀ a, q a = a - β a • 1 - (α a - β a) • e := fun a => rfl
  have hqm : ∀ a, q a ∈ nil α β := fun a => by
    rw [mem_nil, hq]; constructor
    · simp [h.1, he2]
    · simp [h.2.1, he1]
  refine ⟨μ ∘ₗ q.codRestrict _ hqm, e, ?_, fun n => ?_, ?_, he1, he3⟩
  · have : q.codRestrict _ hqm 1 = 0 := Subtype.ext (by simp [hq, h.1, h.2.1])
    rw [LinearMap.comp_apply, this, map_zero]
  · have : q.codRestrict _ hqm n = n := by
      have := mem_nil.1 n.2
      exact Subtype.ext (by simp [hq, this.1, this.2])
    rw [LinearMap.comp_apply, this]
  · have : q.codRestrict _ hqm e = 0 := by
      apply Subtype.ext
      by_cases hab : α = β
      · simp [he4 hab]
      · simp [hq, he1, he3 hab]
    rw [LinearMap.comp_apply, this, map_zero]
end
end BERGQ16
