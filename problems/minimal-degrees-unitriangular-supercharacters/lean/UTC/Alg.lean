import Mathlib
/-! An abstract dimension bound for operators with triangular commutation relations. -/
namespace UTC
open Module

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {F : Type*} [Field F] [Fintype F] {ι : Type*}

/-- One step: adjoining the operators `B u` multiplies the dimension by at least `q`. -/
lemma step (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (A A' : Submodule ℂ (End ℂ W)) (B C : F → End ℂ W)
    (hB : ∀ u, IsUnit (B u)) (hC : ∀ w, IsUnit (C w)) (a : F) (ha : a ≠ 0)
    (hAC : ∀ X ∈ A, ∀ w, X * C w = C w * X)
    (hBC : ∀ u w, B u * C w = ψ (a * u * w) • (C w * B u))
    (hA' : ∀ X ∈ A, ∀ u, X * B u ∈ A') :
    Fintype.card F * finrank ℂ A ≤ finrank ℂ A' := by
  classical
  let f : (F → A) →ₗ[ℂ] A' :=
    { toFun := fun X => ⟨∑ u, (X u : End ℂ W) * B u, A'.sum_mem fun u _ => hA' _ (X u).2 u⟩
      map_add' := fun X Y => by
        ext1; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        ext1; simp [Finset.smul_sum] }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h0 : ∑ u, (X u : End ℂ W) * B u = 0 := congrArg Subtype.val hX
    have h1 : ∀ w, ∑ u, ψ (a * u * w) • ((X u : End ℂ W) * B u) = 0 := by
      intro w
      apply (hC w).mul_left_cancel
      rw [mul_zero, Finset.mul_sum]
      calc ∑ u, C w * ψ (a * u * w) • ((X u : End ℂ W) * B u)
          = ∑ u, ((X u : End ℂ W) * B u) * C w := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [mul_assoc (X u : End ℂ W) (B u) (C w), hBC, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc,
              hAC _ (X u).2 w]
        _ = 0 := by rw [← Finset.sum_mul, h0, zero_mul]
    have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
    have h2 : ∀ v, (X v : End ℂ W) * B v = 0 := by
      intro v
      have h3 : ∑ w, ψ (-(a * v * w)) • ∑ u, ψ (a * u * w) • ((X u : End ℂ W) * B u) = 0 :=
        Finset.sum_eq_zero fun w _ => by rw [h1, smul_zero]
      simp_rw [Finset.smul_sum, smul_smul, ← AddChar.map_add_eq_mul] at h3
      rw [Finset.sum_comm] at h3
      simp_rw [← Finset.sum_smul] at h3
      have h4 : ∀ u, ∑ w, ψ (-(a * v * w) + a * u * w) =
          if u = v then (Fintype.card F : ℂ) else 0 := by
        intro u
        have := AddChar.sum_mulShift (a * (u - v)) hprim
        rw [show (∑ w, ψ (-(a * v * w) + a * u * w)) = ∑ w, ψ (w * (a * (u - v))) from
          Finset.sum_congr rfl fun w _ => by congr 1; ring, this]
        simp [ha, sub_eq_zero]
      simp_rw [h4, ite_smul, zero_smul] at h3
      rw [Finset.sum_ite_eq' Finset.univ v] at h3
      simpa using h3
    funext v
    ext1
    exact (hB v).mul_right_cancel (by rw [h2 v]; simp)
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this

theorem card_pow_le (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) [Nontrivial W] (s : Finset ι) (r : ι → ℕ)
    (B C : ι → F → End ℂ W) (a : ι → F)
    (hB : ∀ x ∈ s, ∀ u, IsUnit (B x u)) (hC : ∀ x ∈ s, ∀ w, IsUnit (C x w))
    (ha : ∀ x ∈ s, a x ≠ 0)
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → r y ≤ r x → ∀ u w, B y u * C x w = C x w * B y u)
    (hdiag : ∀ x ∈ s, ∀ u w, B x u * C x w = ψ (a x * u * w) • (C x w * B x u)) :
    Fintype.card F ^ s.card ≤ finrank ℂ W ^ 2 := by
  classical
  let 𝒜 : Finset ι → Subalgebra ℂ (End ℂ W) := fun t =>
    Algebra.adjoin ℂ {X | ∃ y ∈ t, ∃ u, X = B y u}
  have key : ∀ t : Finset ι, t ⊆ s → Fintype.card F ^ t.card ≤
      finrank ℂ (Subalgebra.toSubmodule (𝒜 t)) := by
    intro t
    induction t using Finset.induction_on_max_value r with
    | empty =>
      intro _
      have : 0 < finrank ℂ (Subalgebra.toSubmodule (𝒜 ∅)) := by
        haveI : Nontrivial (Subalgebra.toSubmodule (𝒜 ∅)) :=
          ⟨⟨⟨1, (𝒜 ∅).one_mem⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
        exact finrank_pos
      rw [Finset.card_empty, pow_zero]; exact this
    | insert x t hx hmax ih =>
      intro hs
      have hxs : x ∈ s := hs (Finset.mem_insert_self _ _)
      have hts : t ⊆ s := fun y hy => hs (Finset.mem_insert_of_mem hy)
      rw [Finset.card_insert_of_notMem hx, pow_succ']
      refine (Nat.mul_le_mul_left _ (ih hts)).trans ?_
      refine step ψ hψ _ _ (B x) (C x) (hB x hxs) (hC x hxs) (a x) (ha x hxs) ?_ (hdiag x hxs) ?_
      · intro X hX w
        have hle : 𝒜 t ≤ Subalgebra.centralizer ℂ {C x w} := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨y, hy, u, rfl⟩
          rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
          rintro _ rfl
          exact (hcomm x hxs y (hts hy) (fun h => hx (h ▸ hy)) (hmax y hy) u w).symm
        exact ((Subalgebra.mem_centralizer_iff ℂ).1 (hle hX) _ rfl).symm
      · intro X hX u
        refine (𝒜 (insert x t)).mul_mem (Algebra.adjoin_mono ?_ hX)
          (Algebra.subset_adjoin ⟨x, Finset.mem_insert_self _ _, u, rfl⟩)
        rintro _ ⟨y, hy, u, rfl⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, u, rfl⟩
  calc _ ≤ _ := key s subset_rfl
    _ ≤ finrank ℂ (End ℂ W) := Submodule.finrank_le _
    _ = finrank ℂ W ^ 2 := by rw [Module.finrank_linearMap, sq]

end UTC
