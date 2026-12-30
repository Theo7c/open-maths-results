/-
Theorem 2: the space of symmetric invariant forms is at most one-dimensional, and a nonzero form
descends to every quotient by a proper ideal. AI-written. Apache 2.0.
-/
import Coc33.Vanish

open Module Set RootPairing

set_option linter.unusedSectionVars false

namespace Coc33

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic]
  {b : P.Base} {K L : Type*} [Field K] [CharP K 3] [LieRing L] [LieAlgebra K L]

local notation "p" => P.pairingIn ℤ

/-- The index of the negative root. -/
local notation "ng" α:max => P.reflectionPerm α α

lemma root_ng (α : ι) : P.root (ng α) = -P.root α := by simp

lemma ng_ng (α : ι) : ng (ng α) = α := P.root.injective (by rw [root_ng, root_ng, neg_neg])

namespace ChevalleyBasis

variable (C : ChevalleyBasis b K L) {φ : LinearMap.BilinForm K L}

lemma e_ng (α : ι) : ⁅C.e α, C.e (ng α)⁆ = C.hh α := C.lie_e_neg α _ (root_ng α)

/-- The coefficient `c_α = φ(e_α, e_{-α})`. -/
def co (φ : LinearMap.BilinForm K L) (α : ι) : K := φ (C.e α) (C.e (ng α))

section
variable (hφ : IsSymmInvariant φ)
include hφ

/-- Equation (3). -/
lemma hh_form (β α : ι) : φ (C.hh β) (C.hh α) = p α β * C.co φ α := by
  rw [← C.e_ng α, ← hφ.2, hh_e, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; rfl

lemma co_rel (α β : ι) : (p α β : K) * C.co φ α = p β α * C.co φ β := by
  rw [← C.hh_form hφ, ← C.hh_form hφ, hφ.1]

lemma co_ng (α : ι) : C.co φ (ng α) = C.co φ α := by
  unfold co; rw [ng_ng, hφ.1]

lemma co_step {α β : ι} (h0 : C.co φ α = 0) (h : ¬ (3 : ℤ) ∣ p β α) : C.co φ β = 0 := by
  have h1 := C.co_rel hφ α β
  rw [h0, mul_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (by rwa [cast0])

/-- If `c_α ≠ 0` then the second alternative of `reach` is impossible at `α`. -/
lemma reach_of_co [P.IsReduced] [P.IsIrreducible] {α : ι} (h : C.co φ α ≠ 0) (S : Set ι)
    (hS : α ∈ S) (hcl : ∀ i ∈ S, ∀ j, ¬ (3 : ℤ) ∣ p j i → j ∈ S) : S = univ := by
  rcases reach (P := P) α with h1 | ⟨β, h1, h2⟩
  · exact h1 S hS hcl
  · have h3 := C.co_rel hφ α β
    rw [(cast0 K _).mpr h1, zero_mul] at h3
    exact absurd ((mul_eq_zero.mp h3).resolve_left (by rwa [cast0])) h

variable [P.IsReduced] [P.IsIrreducible] (hb : 2 ≤ b.support.card)
include hb C

lemma form_zero (h : ∀ α, C.co φ α = 0) : φ = 0 := by
  have hc := isCommTwoCocycle_of_invariant hφ
  have hr := two_roots hb
  refine C.lin_ext (fun β => C.lin_ext (fun γ => ?_) fun α => ?_) fun α =>
    C.lin_ext (fun β => ?_) fun β => ?_
  · rw [C.hh_form hφ, h, mul_zero]; rfl
  · exact C.vanHE hc hr β α
  · rw [hφ.1]; exact C.vanHE hc hr β α
  · by_cases h0 : P.root α + P.root β = 0
    · have : β = ng α := P.root.injective (by rw [root_ng]; exact eq_neg_of_add_eq_zero_right h0)
      rw [this]; exact h α
    · exact C.vanEE hc hr h0

lemma exists_co (h : φ ≠ 0) : ∃ α, C.co φ α ≠ 0 := by
  by_contra! hc
  exact h (C.form_zero hφ hb hc)

/-- Any two symmetric invariant forms are proportional. -/
lemma proportional (h : φ ≠ 0) {ψ : LinearMap.BilinForm K L} (hψ : IsSymmInvariant ψ) :
    ∃ c : K, c • φ = ψ := by
  obtain ⟨α, hα⟩ := C.exists_co hφ hb h
  refine ⟨C.co ψ α / C.co φ α, ?_⟩
  set c := C.co ψ α / C.co φ α
  have hd : IsSymmInvariant (ψ - c • φ) := by
    refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hψ.1 x y, hφ.1 x y]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hψ.2 x y z, hφ.2 x y z]
  have hco : ∀ β, C.co (ψ - c • φ) β = C.co ψ β - c * C.co φ β := fun β => rfl
  have hz : {β | C.co (ψ - c • φ) β = 0} = univ := by
    refine C.reach_of_co hφ hα _ ?_ fun i hi j hj => C.co_step hd hi hj
    simp only [mem_ofPred_eq, hco, c]
    field_simp
    ring
  have h0 := C.form_zero hd hb fun β => by
    have : β ∈ (univ : Set ι) := mem_univ β
    rwa [← hz] at this
  exact (sub_eq_zero.mp h0).symm

omit hb C [P.IsReduced] [P.IsIrreducible] in
/-- Invariance in the first slot moved to the second. -/
lemma inv' (x y z : L) : φ ⁅x, y⁆ z = - φ y ⁅x, z⁆ := by
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hφ.2]

omit [CharP K 3] hφ hb [P.IsReduced] [P.IsIrreducible] in
lemma repr_hh (β : ι) (x : L) :
    (∀ i, C.basis.repr ⁅C.hh β, x⁆ (Sum.inl i) = 0) ∧
    ∀ γ, C.basis.repr ⁅C.hh β, x⁆ (Sum.inr γ) = p γ β * C.basis.repr x (Sum.inr γ) := by
  classical
  constructor
  · intro i
    have : (C.basis.coord (Sum.inl i)) ∘ₗ (LieAlgebra.ad K L (C.hh β) : L →ₗ[K] L) = 0 := by
      refine C.lin_ext (fun α => ?_) fun α => ?_
      · simp [hh_hh]
      · simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
        rw [hh_e, ← C.basis_inr, map_zsmul]
        simp
    exact LinearMap.congr_fun this x
  · intro γ
    have : (C.basis.coord (Sum.inr γ)) ∘ₗ (LieAlgebra.ad K L (C.hh β) : L →ₗ[K] L) =
        (p γ β : K) • C.basis.coord (Sum.inr γ) := by
      refine C.basis.ext ?_
      rintro (i | α)
      · have : C.basis (Sum.inl i) = C.hh i := C.basis_inl i
        simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.smul_apply]
        rw [this, hh_hh, ← this]
        simp
      · simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.smul_apply]
        rw [C.basis_inr, hh_e, ← C.basis_inr, map_zsmul]
        simp only [Basis.coord_apply, Basis.repr_self, smul_eq_mul, zsmul_eq_mul]
        by_cases h : α = γ
        · subst h; rfl
        · rw [Finsupp.single_eq_of_ne (by simpa using fun h' => h h'.symm)]; simp
    exact LinearMap.congr_fun this x

/-- An ideal not contained in the radical of a symmetric invariant form is everything. -/
lemma ideal_top (I : LieIdeal K L) {x₀ y₀ : L} (hx₀ : x₀ ∈ I) (hxy : φ x₀ y₀ ≠ 0) : I = ⊤ := by
  have hc := isCommTwoCocycle_of_invariant hφ
  have hr := two_roots hb
  have h3 := three0 K
  -- some element of `I` pairs nontrivially with a root vector
  have s1 : ∃ x ∈ I, ∃ α, φ x (C.e (ng α)) ≠ 0 := by
    by_contra! hcon
    have hcon' : ∀ x ∈ I, ∀ α, φ x (C.e α) = 0 := fun x hx α => by
      have := hcon x hx (ng α)
      rwa [ng_ng] at this
    have : φ x₀ = 0 := by
      refine C.lin_ext (fun β => ?_) fun α => hcon' x₀ hx₀ α
      rw [← e_ng, ← hφ.2]
      exact hcon' _ (lie_mem_left K L I x₀ _ hx₀) _
    exact hxy (by rw [this]; rfl)
  obtain ⟨x₁, hx₁, α, hα⟩ := s1
  have hngp : ∀ β, p (ng α) β = - p α β := fun β => p_neg (root_ng α) β
  -- pass to a weight vector of weight `α`
  have s2 : ∀ s : Finset ι, ∃ x ∈ I, φ x (C.e (ng α)) ≠ 0 ∧
      ∀ β ∈ s, ⁅C.hh β, x⁆ = (p α β : K) • x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x₁, hx₁, hα, by simp⟩
    | insert β s hβ ih =>
      obtain ⟨x, hx, hxα, hxs⟩ := ih
      set D : L →ₗ[K] L := (LieAlgebra.ad K L (C.hh β) : L →ₗ[K] L) - (p α β : K) • LinearMap.id
        with hD
      have hDa : ∀ y, D y = ⁅C.hh β, y⁆ - (p α β : K) • y := fun y => rfl
      have hDI : ∀ y ∈ I, D y ∈ I := fun y hy => by
        rw [hDa]
        exact sub_mem (lie_mem_right K L I _ _ hy) (I.smul_mem _ hy)
      have hDφ : ∀ y, φ (D y) (C.e (ng α)) = 0 := fun y => by
        rw [hDa, map_sub, LinearMap.sub_apply, inv' hφ, hh_e, hngp, map_zsmul, map_smul,
          LinearMap.smul_apply, zsmul_eq_mul, smul_eq_mul]
        push_cast; ring
      have hDw : ∀ γ, ∀ y, ⁅C.hh γ, D y⁆ = D ⁅C.hh γ, y⁆ := fun γ y => by
        rw [hDa, hDa, lie_sub, lie_smul, leibniz_lie, hh_hh, zero_lie, zero_add]
      have cube : ∀ z : ℤ, (z : K) * z * z = z := fun z => by
        rcases cast_cases K z with h | h | h <;> rw [h] <;> ring
      have hD3 : D ∘ₗ D ∘ₗ D = D := by
        refine C.lin_ext (fun γ => ?_) fun γ => ?_
        · have h1 : D (C.hh γ) = ((-p α β : ℤ) : K) • C.hh γ := by
            rw [hDa, hh_hh, zero_sub, Int.cast_neg, neg_smul]
          simp only [LinearMap.comp_apply, h1, map_smul, smul_smul]
          rw [cube]
        · have h1 : D (C.e γ) = ((p γ β - p α β : ℤ) : K) • C.e γ := by
            rw [hDa, hh_e, Int.cast_sub, sub_smul, Int.cast_smul_eq_zsmul K (p γ β)]
          simp only [LinearMap.comp_apply, h1, map_smul, smul_smul]
          rw [cube]
      refine ⟨x - D (D x), sub_mem hx (hDI _ (hDI _ hx)), ?_, ?_⟩
      · rw [map_sub, LinearMap.sub_apply, hDφ, sub_zero]; exact hxα
      · intro γ hγ
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · have h1 : D (x - D (D x)) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact (LinearMap.congr_fun hD3 x).symm
          rw [hDa, sub_eq_zero] at h1
          exact h1
        · rw [lie_sub, hDw, hDw, hxs γ hγ, map_smul, map_smul, smul_sub]
  have := Fintype.ofFinite ι
  obtain ⟨x, hx, hxα, hw⟩ := s2 Finset.univ
  replace hw := fun β => hw β (Finset.mem_univ β)
  -- its bracket with `e_{-α}` is a multiple of `h_α`
  set a := C.basis.repr x (Sum.inr α)
  have s3 : ⁅x, C.e (ng α)⁆ = a • C.hh α := by
    conv_lhs => rw [← C.basis.sum_repr x]
    rw [sum_lie, Finset.sum_eq_single (Sum.inr α)]
    · rw [smul_lie, C.basis_inr, e_ng]
    · rintro (i | γ) - hne
      · have h1 := (C.repr_hh α x).1 i
        rw [hw α, p_same, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        have h2 : C.basis.repr x (Sum.inl i) = 0 :=
          (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast two_ne K)
        rw [h2, zero_smul, zero_lie]
      · by_cases hz : C.basis.repr x (Sum.inr γ) = 0
        · rw [hz, zero_smul, zero_lie]
        have hγα : γ ≠ α := fun h => hne (by rw [h])
        have heq : ∀ β, (3 : ℤ) ∣ p γ β - p α β := by
          intro β
          have h1 := (C.repr_hh β x).2 γ
          rw [hw β, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
          have h2 := mul_right_cancel₀ hz h1
          rw [← cast0 K]; push_cast; rw [h2, sub_self]
        have h0 : P.root γ ≠ -P.root α := by
          intro h
          have := heq α
          rw [p_neg h, p_same] at this
          omega
        have h1 := (F2 (fun h => hγα (P.root.injective h)) h0 heq).2.2.2
        rw [smul_lie, C.basis_inr, C.lie_e_e_zero, smul_zero]
        · rw [root_ng, ← sub_eq_add_neg, sub_ne_zero]
          exact fun h => hγα (P.root.injective h)
        · rwa [root_ng, ← sub_eq_add_neg]
    · simp
  have s4 : a * φ (C.hh α) (C.hh α) = 2 * φ x (C.e (ng α)) := by
    have h1 : φ ⁅x, C.e (ng α)⁆ (C.hh α) = φ x ⁅C.e (ng α), C.hh α⁆ := hφ.2 _ _ _
    rw [s3, e_hh, hngp, p_same, map_smul, LinearMap.smul_apply, map_zsmul, smul_eq_mul,
      zsmul_eq_mul] at h1
    push_cast at h1
    linear_combination h1
  have s5 : a * φ (C.hh α) (C.hh α) ≠ 0 := by
    rw [s4]; exact mul_ne_zero (two_ne K) hxα
  have ha : a ≠ 0 := left_ne_zero_of_mul s5
  have hcα : C.co φ α ≠ 0 := by
    have := right_ne_zero_of_mul s5
    rw [C.hh_form hφ] at this
    exact right_ne_zero_of_mul this
  have hhα : C.hh α ∈ I := by
    have h1 : ⁅x, C.e (ng α)⁆ ∈ I := lie_mem_left K L I _ _ hx
    rw [s3] at h1
    exact (Submodule.smul_mem_iff I.toSubmodule ha).mp h1
  have stp : ∀ β γ, C.hh β ∈ I → ¬ (3 : ℤ) ∣ p γ β → C.e γ ∈ I := by
    intro β γ hβ h
    have h1 : ⁅C.hh β, C.e γ⁆ ∈ I := lie_mem_left K L I _ _ hβ
    rw [hh_e, ← Int.cast_smul_eq_zsmul K] at h1
    exact (Submodule.smul_mem_iff I.toSubmodule (by rwa [Ne, cast0])).mp h1
  have he : {β | C.e β ∈ I} = univ := by
    refine C.reach_of_co hφ hcα _ (stp α α hhα (by rw [p_same]; norm_num)) ?_
    intro i hi j hj
    refine stp i j ?_ hj
    rw [← e_ng]
    exact lie_mem_left K L I _ _ hi
  have he' : ∀ β, C.e β ∈ I := fun β => by
    have : β ∈ (univ : Set ι) := mem_univ β
    rwa [← he] at this
  rw [← LieSubmodule.toSubmodule_eq_top, eq_top_iff, ← C.basis.span_eq, Submodule.span_le]
  rintro - ⟨i | β, rfl⟩
  · have : C.basis (Sum.inl i) = C.hh i := C.basis_inl i
    rw [this, ← e_ng]
    exact lie_mem_left K L I _ _ (he' _)
  · rw [C.basis_inr]; exact he' β

omit [CharP K 3] C hφ hb [P.IsReduced] [P.IsIrreducible] in
/-- A bilinear form descends to the quotient by a subspace of its radical. -/
lemma desc {V : Type*} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (φ : LinearMap.BilinForm K V) (h1 : ∀ x ∈ S, ∀ y, φ x y = 0) (h2 : ∀ y ∈ S, ∀ x, φ x y = 0) :
    ∃ ψ : LinearMap.BilinForm K (V ⧸ S), ∀ x y, ψ (S.mkQ x) (S.mkQ y) = φ x y := by
  let φ₁ : (V ⧸ S) →ₗ[K] V →ₗ[K] K := S.liftQ φ fun x hx => LinearMap.ext fun y => h1 x hx y
  have h3 : S ≤ LinearMap.ker φ₁.flip := by
    intro y hy
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    exact h2 y hy x
  exact ⟨(S.liftQ φ₁.flip h3).flip, fun x y => rfl⟩

/-- Theorem 2, given one nonzero symmetric invariant form on `L`: on every quotient by a proper
ideal the space of symmetric invariant forms is one-dimensional. -/
theorem finrank_quotient (h : φ ≠ 0) (I : LieIdeal K L) (hI : I ≠ ⊤) :
    finrank K (symmInvariantForms K (L ⧸ I)) = 1 := by
  have hrad : ∀ x ∈ I, ∀ y, φ x y = 0 := by
    intro x hx y
    by_contra hxy
    exact hI (C.ideal_top hφ hb I hx hxy)
  obtain ⟨ψ₀, hψ₀⟩ := desc I.toSubmodule φ hrad fun y hy x => by rw [hφ.1]; exact hrad y hy x
  let ψ : LinearMap.BilinForm K (L ⧸ I) := ψ₀
  have hpull : pull I ψ = φ := LinearMap.ext₂ hψ₀
  have hψ : IsSymmInvariant ψ := pull_invariant_iff.mp (by rwa [hpull])
  have hne : ψ ≠ 0 := by
    rintro h0
    apply h
    rw [← hpull, h0]; rfl
  refine finrank_one _ ψ hψ hne fun ψ' hψ' => ?_
  obtain ⟨c, hc⟩ := C.proportional hφ hb h (pull_invariant_iff.mpr hψ')
  refine ⟨c, ?_⟩
  rw [← hpull] at hc
  refine LinearMap.ext₂ fun x y => ?_
  obtain ⟨x, rfl⟩ := mk_surj I x
  obtain ⟨y, rfl⟩ := mk_surj I y
  exact LinearMap.congr_fun₂ hc x y

theorem finrank_eq_one' (h : φ ≠ 0) : finrank K (symmInvariantForms K L) = 1 :=
  finrank_one _ φ hφ h fun _ hψ => C.proportional hφ hb h hψ

end

end ChevalleyBasis

end Coc33
