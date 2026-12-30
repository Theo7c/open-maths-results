/-
Theorem 1: over a field of characteristic 3, commutative 2-cocycles on a Lie algebra with a
Chevalley basis of rank at least 2, and on its quotients, are the symmetric invariant forms.
AI-written. Apache 2.0.
-/
import Coc33.Roots

open Module Set RootPairing

set_option linter.unusedSectionVars false

namespace Coc33

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic]
  {b : P.Base} {K L : Type*} [Field K] [CharP K 3] [LieRing L] [LieAlgebra K L]

local notation "p" => P.pairingIn ℤ

section char3
variable (K)

lemma three0 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3

lemma two_ne : (2 : K) ≠ 0 := by
  intro h
  exact one_ne_zero (α := K) (by linear_combination three0 K - h)

lemma cast0 (z : ℤ) : (z : K) = 0 ↔ (3 : ℤ) ∣ z := CharP.intCast_eq_zero_iff K 3 z

lemma cast_cases (z : ℤ) : (z : K) = 0 ∨ (z : K) = 1 ∨ (z : K) = -1 := by
  have h : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases h with h | h | h
  · left; rw [cast0]; omega
  · right; left
    have : ((z - 1 : ℤ) : K) = 0 := by rw [cast0]; omega
    push_cast at this; linear_combination this
  · right; right
    have : ((z + 1 : ℤ) : K) = 0 := by rw [cast0]; omega
    push_cast at this; linear_combination this

end char3

namespace ChevalleyBasis

section general
variable {A : Type*} [CommRing A] [LieAlgebra A L] (C : ChevalleyBasis b A L)

/-- The element `h_α`. -/
def hh (α : ι) : L := C.h (P.corootSpanMem ℤ α)

lemma hh_e (β α : ι) : ⁅C.hh β, C.e α⁆ = p α β • C.e α := C.lie_h_e β α

lemma e_hh (β α : ι) : ⁅C.e α, C.hh β⁆ = (-p α β) • C.e α := by
  rw [← lie_skew, hh_e, neg_smul]

lemma hh_hh (β α : ι) : ⁅C.hh β, C.hh α⁆ = 0 := C.lie_h_h _ _

lemma ee_cases {α β : ι} (h0 : P.root α + P.root β ≠ 0) :
    ⁅C.e α, C.e β⁆ = 0 ∨ ∃ k, ∃ z : ℤ, P.root k = P.root α + P.root β ∧
      ⁅C.e α, C.e β⁆ = z • C.e k := by
  by_cases h : P.root α + P.root β ∈ range P.root
  · obtain ⟨k, hk⟩ := h
    right
    rcases C.lie_e_e α β k hk with h | h
    · exact ⟨k, _, hk, h⟩
    · exact ⟨k, _, hk, h⟩
  · exact Or.inl (C.lie_e_e_zero α β h0 h)

/-- Two linear maps agree if they agree on the Chevalley basis. -/
lemma lin_ext {V : Type*} [AddCommGroup V] [Module A V] {f g : L →ₗ[A] V}
    (h1 : ∀ α, f (C.hh α) = g (C.hh α)) (h2 : ∀ α, f (C.e α) = g (C.e α)) : f = g := by
  refine C.basis.ext ?_
  rintro (i | α)
  · rw [C.basis_inl]; exact h1 i
  · rw [C.basis_inr]; exact h2 α

end general

variable (C : ChevalleyBasis b K L) {φ : LinearMap.BilinForm K L}

lemma ee_unit {α β k : ι} (hk : P.root k = P.root α + P.root β)
    (hr : P.chainBotCoeff α β ≤ 1) :
    ∃ z : ℤ, (z : K) ≠ 0 ∧ ⁅C.e α, C.e β⁆ = z • C.e k := by
  rcases C.lie_e_e α β k hk with h | h
  · exact ⟨_, by rw [Ne, cast0]; omega, h⟩
  · exact ⟨_, by rw [Ne, cast0]; omega, h⟩

section
variable (hφ : IsCommTwoCocycle φ)
include hφ

/-- Equation (1). -/
lemma eq1 (β μ ν : ι) :
    ((p μ β : K) - p ν β) * φ (C.e μ) (C.e ν) + φ ⁅C.e μ, C.e ν⁆ (C.hh β) = 0 := by
  have h := hφ.2 (C.hh β) (C.e μ) (C.e ν)
  rw [hh_e, e_hh] at h
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_neg] at h
  rw [hφ.1 (C.e ν) (C.e μ)] at h
  linear_combination h

variable [P.IsReduced]

/-- Case A, distinct roots. -/
lemma vanA {μ ν : ι} (hne : P.root μ ≠ P.root ν) (h0 : P.root μ + P.root ν ≠ 0)
    (hr : P.root μ + P.root ν ∉ range P.root) : φ (C.e μ) (C.e ν) = 0 := by
  by_contra hc
  refine hr (F2 hne (fun h => h0 (by rw [h]; simp)) fun β => ?_).2.2.1
  have h := C.eq1 hφ β μ ν
  rw [C.lie_e_e_zero μ ν h0 hr] at h
  simp only [map_zero, LinearMap.zero_apply, add_zero] at h
  rw [← cast0 K]
  push_cast
  exact (mul_eq_zero.mp h).resolve_right hc

variable [P.IsIrreducible] (hrk : ∃ i j, P.root i ≠ P.root j ∧ P.root i ≠ -P.root j)
include hrk

/-- Case A, degree `2α`. -/
lemma vanD (α : ι) : φ (C.e α) (C.e α) = 0 := by
  obtain ⟨β, γ, ha, hc⟩ := F1 hrk α
  obtain ⟨z, hz, hN⟩ := C.ee_unit ha hc
  have key : ∀ β γ : ι, P.root α = P.root β + P.root γ →
      φ ⁅C.e α, C.e β⁆ (C.e γ) = 0 := by
    intro β γ ha
    have h0 : P.root α + P.root β ≠ 0 := by
      intro h
      refine root_add_self_notMem (P := P) α ⟨γ, ?_⟩
      have h1 : P.root γ = P.root α - P.root β := by rw [ha]; abel
      rw [h1, eq_neg_of_add_eq_zero_right h]; abel
    rcases C.ee_cases h0 with h | ⟨k, z, hk, h⟩
    · rw [h]; simp
    · rw [h]
      have hs : P.root k + P.root γ = P.root α + P.root α := by
        rw [hk]; nth_rw 3 [ha]; abel
      rw [map_zsmul, LinearMap.smul_apply, C.vanA hφ, smul_zero]
      · intro h1
        rw [hk, ha] at h1
        refine root_add_self_ne (P := P) β ?_
        have h2 : P.root β + P.root β = (P.root β + P.root γ + P.root β) - P.root γ := by abel
        rw [h2, h1, sub_self]
      · rw [hs]; exact root_add_self_ne α
      · rw [hs]; exact root_add_self_notMem α
  have h := hφ.2 (C.e β) (C.e γ) (C.e α)
  have h2 : φ ⁅C.e γ, C.e α⁆ (C.e β) = 0 := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, key γ β (by rw [ha, add_comm]), neg_zero]
  rw [key β γ ha, h2, hN, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at h
  simpa [hz] using h

/-- Case B, first half: the Cartan part is orthogonal to the root vectors. -/
lemma vanHE (β α : ι) : φ (C.hh β) (C.e α) = 0 := by
  set t := φ (C.e α) (C.hh α) with ht
  have h3 := three0 K
  have hf : ∀ β, φ (C.e α) (C.hh β) = -(p α β : K) * t := by
    intro β
    have h := hφ.2 (C.hh β) (C.hh α) (C.e α)
    rw [hh_hh, e_hh, hh_e, p_same] at h
    simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_neg, map_zero,
      LinearMap.zero_apply] at h
    push_cast at h
    linear_combination -h + φ (C.e α) (C.hh β) * h3
  suffices t = 0 by rw [hφ.1, hf, this, mul_zero]
  by_contra ht0
  obtain ⟨μ, ν, ha, hc⟩ := F1 hrk α
  obtain ⟨z, hz, hN⟩ := C.ee_unit ha hc
  set c := φ (C.e μ) (C.e ν)
  have h1 : ∀ β, ((p μ β : K) - p ν β) * c = z * ((p μ β : K) + p ν β) * t := by
    intro β
    have h := C.eq1 hφ β μ ν
    rw [hN, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hf, p_add ha] at h
    push_cast at h
    linear_combination h
  have hs : (p μ α : K) + p ν α = 2 := by
    rw [← Int.cast_add, ← p_add ha, p_same]; norm_num
  have h2 := h1 α
  rw [hs] at h2
  have hμ := h1 μ
  have hν := h1 ν
  rw [p_same] at hμ hν
  push_cast at hμ hν
  have hzt : (z : K) * t ≠ 0 := mul_ne_zero hz ht0
  rcases cast_cases K (p μ α - p ν α) with hm | hm | hm <;> push_cast at hm <;> rw [hm] at h2
  · exact hzt (by linear_combination h2 + (z : K) * t * h3)
  · -- `c = 2 z t`
    have : (z : K) * t * 1 = 0 := by
      rw [one_mul] at h2
      rw [h2] at hμ
      linear_combination -hμ + (z : K) * t * (1 - (p ν μ : K)) * h3
    exact hzt (by simpa using this)
  · have h2' : c = -(z * 2 * t) := by linear_combination -h2
    have : (z : K) * t * 1 = 0 := by
      rw [h2'] at hν
      linear_combination -hν + (z : K) * t * (1 - (p μ ν : K)) * h3
    exact hzt (by simpa using this)

/-- Vanishing of a cocycle on two root vectors whose roots do not sum to zero. -/
lemma vanEE {μ ν : ι} (h0 : P.root μ + P.root ν ≠ 0) : φ (C.e μ) (C.e ν) = 0 := by
  by_cases hr : P.root μ + P.root ν ∈ range P.root
  swap
  · by_cases hne : P.root μ = P.root ν
    · rw [P.root.injective hne]; exact C.vanD hφ hrk ν
    · exact C.vanA hφ hne h0 hr
  obtain ⟨α, hα⟩ := hr
  by_contra hc
  have hne : P.root μ ≠ P.root ν := by
    intro h
    exact root_add_self_notMem (P := P) ν ⟨α, by rw [hα, h]⟩
  have hne' : P.root μ ≠ -P.root ν := fun h => h0 (by rw [h]; simp)
  have heq : ∀ β, (3 : ℤ) ∣ p μ β - p ν β := by
    intro β
    have h := C.eq1 hφ β μ ν
    have h1 : φ ⁅C.e μ, C.e ν⁆ (C.hh β) = 0 := by
      rcases C.ee_cases h0 with h | ⟨k, z, -, h⟩
      · rw [h]; simp
      · rw [h, map_zsmul, LinearMap.smul_apply, hφ.1, C.vanHE hφ hrk, smul_zero]
    rw [h1, add_zero] at h
    rw [← cast0 K]
    push_cast
    exact (mul_eq_zero.mp h).resolve_right hc
  obtain ⟨δ, hδ⟩ := exists_neg (P := P) ν
  obtain ⟨h1, h2⟩ := F2' hne hne' heq hα hδ
  have hαν : P.root α + P.root ν ≠ 0 := by
    intro h
    refine root_add_self_notMem (P := P) ν ?_
    obtain ⟨μ', hμ'⟩ := exists_neg (P := P) μ
    refine ⟨μ', ?_⟩
    rw [hμ', neg_eq_iff_add_eq_zero, ← h, hα]; abel
  have hμ : P.root μ = P.root δ + P.root α := by rw [hδ, hα]; abel
  obtain ⟨z, hz, hN⟩ := C.ee_unit hμ (by omega)
  have h := hφ.2 (C.e δ) (C.e α) (C.e ν)
  rw [hN, C.lie_e_neg ν δ hδ, C.lie_e_e_zero α ν hαν h1, map_zsmul, LinearMap.smul_apply,
    zsmul_eq_mul] at h
  have h4 : φ (C.h (P.corootSpanMem ℤ ν)) (C.e α) = 0 := C.vanHE hφ hrk ν α
  rw [h4] at h
  simp only [map_zero, LinearMap.zero_apply, add_zero, mul_eq_zero] at h
  exact h.elim hz hc

omit hrk [P.IsIrreducible] [P.IsReduced] [CharP K 3] C in
/-- Commutative 2-cocycles are stable under inner derivations (Lemma 3.1 of the paper). -/
lemma lie_cocycle (u : L) :
    IsCommTwoCocycle (φ ∘ₗ (LieAlgebra.ad K L u : L →ₗ[K] L) +
      φ.compl₂ (LieAlgebra.ad K L u : L →ₗ[K] L)) := by
  constructor
  · intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      LieAlgebra.ad_apply]
    rw [hφ.1 ⁅u, x⁆ y, hφ.1 x ⁅u, y⁆, add_comm]
  · intro x y z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      LieAlgebra.ad_apply]
    have a := hφ.2 ⁅u, x⁆ y z
    have b := hφ.2 x ⁅u, y⁆ z
    have c := hφ.2 x y ⁅u, z⁆
    rw [leibniz_lie u x y, leibniz_lie u z x, leibniz_lie u y z]
    simp only [map_add, LinearMap.add_apply]
    linear_combination a + b + c

include C in
/-- A commutative 2-cocycle is invariant. -/
theorem invariant : IsSymmInvariant φ := by
  have key : ∀ u, (φ ∘ₗ (LieAlgebra.ad K L u : L →ₗ[K] L) +
      φ.compl₂ (LieAlgebra.ad K L u : L →ₗ[K] L)) = 0 := by
    -- for `u` in the Chevalley basis
    have hbas : ∀ u, ((∃ β, u = C.hh β) ∨ ∃ α, u = C.e α) →
        (φ ∘ₗ (LieAlgebra.ad K L u : L →ₗ[K] L) +
          φ.compl₂ (LieAlgebra.ad K L u : L →ₗ[K] L)) = 0 := by
      intro u hu
      have hψ := lie_cocycle hφ u
      refine C.lin_ext (fun β => C.lin_ext (fun γ => ?_) fun α => ?_) fun α =>
        C.lin_ext (fun β => ?_) fun β => ?_
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
          LieAlgebra.ad_apply, LinearMap.zero_apply]
        rcases hu with ⟨δ, rfl⟩ | ⟨δ, rfl⟩
        · rw [hh_hh, hh_hh]; simp
        · rw [e_hh, e_hh, map_zsmul, map_zsmul, LinearMap.smul_apply, C.vanHE hφ hrk,
            hφ.1, C.vanHE hφ hrk]
          simp
      · exact C.vanHE hψ hrk β α
      · rw [hψ.1]; exact C.vanHE hψ hrk β α
      · by_cases h0 : P.root α + P.root β = 0
        swap
        · exact C.vanEE hψ hrk h0
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
          LieAlgebra.ad_apply, LinearMap.zero_apply]
        rcases hu with ⟨δ, rfl⟩ | ⟨δ, rfl⟩
        · rw [hh_e, hh_e, p_neg (eq_neg_of_add_eq_zero_right h0)]
          simp
        · have key : ∀ α β, P.root α + P.root β = 0 → φ ⁅C.e δ, C.e α⁆ (C.e β) = 0 := by
            intro α β h0
            by_cases h1 : P.root δ + P.root α = 0
            · rw [C.lie_e_neg δ α (eq_neg_of_add_eq_zero_right h1)]
              exact C.vanHE hφ hrk δ β
            · rcases C.ee_cases h1 with h | ⟨k, z, hk, h⟩
              · rw [h]; simp
              · rw [h, map_zsmul, LinearMap.smul_apply, C.vanEE hφ hrk, smul_zero]
                rw [hk, add_assoc, h0, add_zero]
                exact P.ne_zero δ
          rw [key α β h0, hφ.1, key β α (by rw [add_comm, h0]), add_zero]
    intro u
    refine LinearMap.ext₂ fun x y => ?_
    have hlin : (φ.flip y) ∘ₗ (LieAlgebra.ad K L x : L →ₗ[K] L) +
        (φ x) ∘ₗ (LieAlgebra.ad K L y : L →ₗ[K] L) = 0 := by
      have aux : ∀ u, ((∃ β, u = C.hh β) ∨ ∃ α, u = C.e α) →
          φ ⁅x, u⁆ y + φ x ⁅y, u⁆ = 0 := by
        intro u hu
        have h := LinearMap.congr_fun₂ (hbas u hu) x y
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
          LieAlgebra.ad_apply, LinearMap.zero_apply] at h
        rw [← lie_skew x u, ← lie_skew y u]
        simp only [map_neg, LinearMap.neg_apply]
        linear_combination -h
      exact C.lin_ext (fun β => aux _ (Or.inl ⟨β, rfl⟩)) fun α => aux _ (Or.inr ⟨α, rfl⟩)
    have h : φ ⁅x, u⁆ y + φ x ⁅y, u⁆ = 0 := LinearMap.congr_fun hlin u
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      LieAlgebra.ad_apply, LinearMap.zero_apply]
    rw [← lie_skew u x, ← lie_skew u y]
    simp only [map_neg, LinearMap.neg_apply]
    linear_combination -h
  refine ⟨hφ.1, fun x y z => ?_⟩
  have h := LinearMap.congr_fun₂ (key y) x z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LieAlgebra.ad_apply, LinearMap.zero_apply] at h
  rw [← lie_skew, map_neg, LinearMap.neg_apply]
  linear_combination -h

end

end ChevalleyBasis

/-- In characteristic 3 a symmetric invariant form is a commutative 2-cocycle, on any Lie
algebra. -/
lemma isCommTwoCocycle_of_invariant {φ : LinearMap.BilinForm K L} (h : IsSymmInvariant φ) :
    IsCommTwoCocycle φ := by
  refine ⟨h.1, fun x y z => ?_⟩
  have h1 : φ ⁅z, x⁆ y = φ ⁅x, y⁆ z := by rw [h.2, h.1]
  have h2 : φ ⁅y, z⁆ x = φ ⁅x, y⁆ z := by rw [h.1, h.2 x y z]
  rw [h1, h2]
  linear_combination φ ⁅x, y⁆ z * three0 K

lemma two_roots (hb : 2 ≤ b.support.card) :
    ∃ i j, P.root i ≠ P.root j ∧ P.root i ≠ -P.root j := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hb
  exact ⟨i, j, fun h => hij (P.root.injective h), b.root_ne_neg_of_ne hi hj hij⟩

variable [P.IsReduced] [P.IsIrreducible]

/-- Theorem 1 for the algebra itself. -/
theorem ChevalleyBasis.cocycle_iff (C : ChevalleyBasis b K L) (hb : 2 ≤ b.support.card)
    (φ : LinearMap.BilinForm K L) : IsCommTwoCocycle φ ↔ IsSymmInvariant φ :=
  ⟨fun h => C.invariant h (two_roots hb), isCommTwoCocycle_of_invariant⟩

/-- The pullback to `L` of a bilinear form on `L ⧸ I`. -/
def pull (I : LieIdeal K L) (φ : LinearMap.BilinForm K (L ⧸ I)) : LinearMap.BilinForm K L :=
  φ.compl₁₂ (LieSubmodule.Quotient.mk' I : L →ₗ[K] L ⧸ I)
    (LieSubmodule.Quotient.mk' I : L →ₗ[K] L ⧸ I)

omit [CharP K 3] in
lemma pull_apply (I : LieIdeal K L) (φ : LinearMap.BilinForm K (L ⧸ I)) (x y : L) :
    pull I φ x y = φ (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) := rfl

omit [CharP K 3] in
lemma mk_surj (I : LieIdeal K L) :
    Function.Surjective (LieSubmodule.Quotient.mk : L → L ⧸ I) :=
  Submodule.Quotient.mk_surjective _

omit [CharP K 3] in
lemma pull_cocycle {I : LieIdeal K L} {φ : LinearMap.BilinForm K (L ⧸ I)}
    (h : IsCommTwoCocycle φ) : IsCommTwoCocycle (pull I φ) := by
  refine ⟨fun x y => h.1 _ _, fun x y z => ?_⟩
  simp only [pull_apply, LieSubmodule.Quotient.mk_bracket]
  exact h.2 _ _ _

omit [CharP K 3] in
lemma pull_invariant_iff {I : LieIdeal K L} {φ : LinearMap.BilinForm K (L ⧸ I)} :
    IsSymmInvariant (pull I φ) ↔ IsSymmInvariant φ := by
  constructor
  · intro h
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := mk_surj I x
      obtain ⟨y, rfl⟩ := mk_surj I y
      exact h.1 x y
    · intro x y z
      obtain ⟨x, rfl⟩ := mk_surj I x
      obtain ⟨y, rfl⟩ := mk_surj I y
      obtain ⟨z, rfl⟩ := mk_surj I z
      have := h.2 x y z
      simpa only [pull_apply, LieSubmodule.Quotient.mk_bracket] using this
  · intro h
    refine ⟨fun x y => h.1 _ _, fun x y z => ?_⟩
    simp only [pull_apply, LieSubmodule.Quotient.mk_bracket]
    exact h.2 _ _ _

/-- Theorem 1 for every quotient. -/
theorem ChevalleyBasis.cocycle_iff_quotient (C : ChevalleyBasis b K L)
    (hb : 2 ≤ b.support.card) (I : LieIdeal K L) (φ : LinearMap.BilinForm K (L ⧸ I)) :
    IsCommTwoCocycle φ ↔ IsSymmInvariant φ :=
  ⟨fun h => pull_invariant_iff.mp ((C.cocycle_iff hb _).mp (pull_cocycle h)),
    isCommTwoCocycle_of_invariant⟩

omit [CharP K 3] in
/-- A space of bilinear forms spanned by one nonzero element is one-dimensional. -/
lemma finrank_one {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K (LinearMap.BilinForm K V)) (v : LinearMap.BilinForm K V)
    (hv : v ∈ S) (h0 : v ≠ 0) (h : ∀ w ∈ S, ∃ c : K, c • v = w) : finrank K S = 1 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, v x y ≠ 0 := by
    by_contra! h'
    exact h0 (LinearMap.ext₂ h')
  have hbij : Function.Bijective (LinearMap.toSpanSingleton K S ⟨v, hv⟩) := by
    constructor
    · intro c c' hc
      have h1 : c • v = c' • v := congrArg Subtype.val hc
      have h2 : c * v x y = c' * v x y := LinearMap.congr_fun₂ h1 x y
      exact mul_right_cancel₀ hxy h2
    · rintro ⟨w, hw⟩
      obtain ⟨c, hc⟩ := h w hw
      exact ⟨c, Subtype.ext hc⟩
  rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, finrank_self]

end Coc33
