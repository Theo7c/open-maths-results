/-
Every irreducible reduced crystallographic root system has a Lie algebra with a Chevalley basis:
Geck's algebra. AI-written. Apache 2.0.
-/
import Coc33.Strings

open Module Set RootPairing LieAlgebra LieAlgebra.IsKilling LieModule

set_option linter.unusedSectionVars false

namespace Coc33

section Killing

variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [IsKilling F L] {H : LieSubalgebra F L} [H.IsCartanSubalgebra]

/-- An involution acting as `-1` on the Cartan subalgebra swaps opposite root spaces. -/
lemma theta_mem (θ : L →ₗ⁅F⁆ L) (hθH : ∀ t : H, θ t = -(t : L)) {χ : H → F} {x : L}
    (hx : x ∈ rootSpace H χ) : θ x ∈ rootSpace H (-χ) := by
  refine (mem_genWeightSpace L (-χ) (θ x)).mpr fun t => ⟨1, ?_⟩
  have h1 : ⁅t, x⁆ = χ t • x := lie_eq_smul_of_mem_rootSpace hx t
  have h2 : ⁅(t : L), θ x⁆ = -(χ t • θ x) := by
    have := congrArg θ h1
    rw [map_smul, LieSubalgebra.coe_bracket_of_module, LieHom.map_lie, hθH, neg_lie] at this
    rw [← this, neg_neg]
  simp [LieSubalgebra.coe_bracket_of_module, h2]

/-- A normalised root vector. -/
lemma exists_normalised (θ : L →ₗ⁅F⁆ L) (hθH : ∀ t : H, θ t = -(t : L)) (hθθ : ∀ x, θ (θ x) = x)
    (χ : Weight F H L) (hχ : χ.IsNonZero) :
    ∃ x ∈ rootSpace H χ, ⁅x, -θ x⁆ = (coroot χ : L) := by
  obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hχ
  have hh := t.h_eq_coroot hχ he hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact t.h_ne_zero (by rw [← t.lie_e_f, lie_zero])
  have he0 : e ≠ 0 := by
    rintro rfl
    exact t.h_ne_zero (by rw [← t.lie_e_f, zero_lie])
  have hy : -θ e ∈ rootSpace H (-χ : Weight F H L) := neg_mem (theta_mem θ hθH he)
  have hs := toSubmodule_rootSpace_eq_span (-χ) (Weight.IsNonZero.neg hχ) f hf0 hf
  have hy' : -θ e ∈ (rootSpace H (-χ : Weight F H L)).toSubmodule := hy
  rw [hs, Submodule.mem_span_singleton] at hy'
  obtain ⟨d, hd⟩ := hy'
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    have : θ e = 0 := neg_eq_zero.mp hd.symm
    exact he0 (by rw [← hθθ e, this, map_zero])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d⁻¹) (n := 2) two_pos
  refine ⟨s • e, (rootSpace H χ).smul_mem s he, ?_⟩
  rw [map_smul, ← smul_neg, smul_lie, lie_smul, ← hd, lie_smul, t.lie_e_f, smul_smul, smul_smul,
    ← sq, hs, inv_mul_cancel₀ hd0, one_smul, hh]

end Killing

section Build

variable {ι F M N : Type*} [Finite ι] [Field F] [CharZero F] [IsAlgClosed F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)
  {L : Type*} [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [IsKilling F L] {H : LieSubalgebra F L} [H.IsCartanSubalgebra]

local notation "p" => P.pairingIn ℤ
local notation "nn" i => P.reflectionPerm i i

lemma root_nn (i : ι) : P.root (nn i) = -P.root i := by simp

lemma nn_nn (i : ι) : (nn (nn i)) = i :=
  P.root.injective (by rw [root_nn, root_nn, neg_neg])

omit [IsAlgClosed F] [P.IsReduced] [P.IsRootSystem] in
lemma pos_nn (i : ι) : b.IsPos (nn i) ↔ ¬ b.IsPos i := RootPairing.Base.IsPos.neg_iff_not b i

/-- A semisimple Lie algebra whose root system is `P`, with an involution that is `-1` on the
Cartan subalgebra, has a Chevalley basis. -/
theorem exists_chevalleyBasis (E : P.Equiv (rootSystem H)) (θ : L →ₗ⁅F⁆ L)
    (hθH : ∀ t : H, θ t = -(t : L)) (hθθ : ∀ x, θ (θ x) = x) :
    Nonempty (ChevalleyBasis b F L) := by
  classical
  have := Fintype.ofFinite ι
  let w : ι → Weight F H L := fun i => (E.indexEquiv i).1
  have w0 : ∀ i, (w i).IsNonZero := fun i => LieSubalgebra.isNonZero_coe_root _
  have wr : ∀ i, E.weightEquiv (P.root i) = (w i).toLinear := fun i =>
    RootPairing.Hom.root_weightMap_apply P _ i E.toHom
  have wn : ∀ i j, P.root j = -P.root i → ((w j : Weight F H L) : H → F) = -(w i : H → F) := by
    intro i j h
    have := wr j
    rw [h, map_neg, wr] at this
    ext t
    simpa using (LinearMap.congr_fun this t).symm
  have wa : ∀ i j k, P.root k = P.root i + P.root j →
      ((w k : Weight F H L) : H → F) = (w i : H → F) + (w j : H → F) := by
    intro i j k h
    have := wr k
    rw [h, map_add, wr, wr] at this
    ext t
    simpa using (LinearMap.congr_fun this t).symm
  have wc : ∀ i, E.coweightEquiv.symm (P.coroot i) = coroot (w i) := by
    intro i
    rw [LinearEquiv.symm_apply_eq]
    have := RootPairing.Hom.coroot_coweightMap_apply P _ (E.indexEquiv i) E.toHom
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have wp : ∀ i j, (w i) (coroot (w j)) = (p i j : F) := by
    intro i j
    rw [cast_p, ← RootPairing.Hom.pairing E.toHom (i := i) (j := j)]
    rfl
  let hc : P.corootSpan ℤ →+ L :=
    (H.toSubmodule.subtype.toAddMonoidHom.comp
      E.coweightEquiv.symm.toLinearMap.toAddMonoidHom).comp
      (P.corootSpan ℤ).subtype.toAddMonoidHom
  have hcH : ∀ x, hc x = ((E.coweightEquiv.symm (x : N) : H) : L) := fun x => rfl
  have hci : ∀ i, hc (P.corootSpanMem ℤ i) = ((coroot (w i) : H) : L) := fun i => by
    rw [hcH, ← wc]
  choose X hX hXX using fun i => exists_normalised θ hθH hθθ (w i) (w0 i)
  let e : ι → L := fun i => if b.IsPos i then X i else -θ (X (nn i))
  have hnr : ∀ i, P.root (nn i) = -P.root i := fun i => by simp
  have he : ∀ i, e i ∈ rootSpace H (w i) := by
    intro i
    by_cases hi : b.IsPos i
    · simpa [e, hi] using hX i
    · simp only [e, hi, ite_false]
      have h1 := neg_mem (theta_mem θ hθH (hX (nn i)))
      rwa [wn i _ (hnr i), neg_neg] at h1
  have hθe : ∀ i, θ (e i) = -e (nn i) := by
    intro i
    by_cases hi : b.IsPos i
    · have hi' : ¬ b.IsPos (nn i) := fun h => (pos_nn b i).mp h hi
      simp only [e, hi, hi', ite_true, ite_false, neg_neg]
      rw [nn_nn]
    · have hi' : b.IsPos (nn i) := (pos_nn b i).mpr hi
      simp only [e, hi, hi', ite_true, ite_false, map_neg, hθθ]
  have hcn : ∀ i, (coroot (w (nn i)) : L) = -(coroot (w i) : L) := by
    intro i
    rw [← wc, ← wc, P.coroot_reflectionPerm, RootPairing.coreflection_apply_self, map_neg]
    rfl
  have hen : ∀ i, ⁅e i, e (nn i)⁆ = (coroot (w i) : L) := by
    intro i
    by_cases hi : b.IsPos i
    · have hi' : ¬ b.IsPos (nn i) := fun h => (pos_nn b i).mp h hi
      simp only [e, hi, hi', ite_true, ite_false]
      rw [nn_nn]
      exact hXX i
    · have hi' : b.IsPos (nn i) := (pos_nn b i).mpr hi
      simp only [e, hi, hi', ite_true, ite_false]
      rw [← lie_skew, hXX, hcn, neg_neg]
  have cne : ∀ i, (coroot (w i) : L) ≠ 0 := by
    intro i h
    have h1 : coroot (w i) = 0 := by exact_mod_cast h
    exact w0 i (coroot_eq_zero_iff.mp h1)
  have he0 : ∀ i, e i ≠ 0 := by
    intro i h
    apply cne i
    rw [← hen i, h, zero_lie]
  have h_e : ∀ i j, ⁅((coroot (w i) : H) : L), e j⁆ = (p j i : F) • e j := by
    intro i j
    have := lie_eq_smul_of_mem_rootSpace (he j) (coroot (w i))
    rw [wp] at this
    exact this
  have e_neg : ∀ i j, P.root j = -P.root i → ⁅e i, e j⁆ = (coroot (w i) : L) := by
    intro i j h
    have : j = nn i := P.root.injective (by rw [h, hnr])
    rw [this, hen]
  have hbr : ∀ i j, ⁅e i, e j⁆ ∈ rootSpace H ((w i : H → F) + (w j : H → F)) := fun i j =>
    lie_mem_genWeightSpace_of_mem_genWeightSpace (he i) (he j)
  have e_add : ∀ i j k, P.root k = P.root i + P.root j → ∃ n : F, ⁅e i, e j⁆ = n • e k := by
    intro i j k h
    have h1 := hbr i j
    rw [← wa i j k h] at h1
    have h2 : ⁅e i, e j⁆ ∈ (rootSpace H (w k)).toSubmodule := h1
    rw [toSubmodule_rootSpace_eq_span (w k) (w0 k) (e k) (he0 k) (he k),
      Submodule.mem_span_singleton] at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, hn.symm⟩
  have e_zero : ∀ i j, P.root i + P.root j ≠ 0 → P.root i + P.root j ∉ range P.root →
      ⁅e i, e j⁆ = 0 := by
    intro i j h0 hr
    by_contra hne
    have hW : genWeightSpace L ((w i : H → F) + (w j : H → F)) ≠ ⊥ := by
      intro hb
      have := hbr i j
      rw [rootSpace, hb, LieSubmodule.mem_bot] at this
      exact hne this
    let v : Weight F H L := ⟨(w i : H → F) + (w j : H → F), hW⟩
    have hv : v.toLinear = E.weightEquiv (P.root i + P.root j) := by
      rw [map_add, wr, wr]
      ext t
      simp [v]
    have hv0 : v.IsNonZero := by
      intro hz
      apply h0
      apply E.weightEquiv.injective
      rw [← hv, map_zero]
      ext t
      simpa using congrFun hz t
    apply hr
    refine ⟨E.indexEquiv.symm ⟨v, by simpa using hv0⟩, ?_⟩
    apply E.weightEquiv.injective
    rw [wr, ← hv]
    simp [w]
  let κ := killingForm F L
  have κs : ∀ x y, κ x y = κ y x := LieModule.traceForm_comm F L L
  have κi : ∀ x y z, κ ⁅x, y⁆ z = κ x ⁅y, z⁆ := LieModule.traceForm_apply_lie_apply F L L
  have κ0 : ∀ i, κ (e i) (e (nn i)) ≠ 0 := by
    intro i h
    have h1 := he (nn i)
    rw [wn i _ (hnr i)] at h1
    have h2 := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg (he i) h1
    change ⁅e i, e (nn i)⁆ = κ (e i) (e (nn i)) • _ at h2
    rw [h, zero_smul, hen] at h2
    exact cne i h2
  have κee : ∀ i j, j ≠ (nn i) → κ (e i) (e j) = 0 := by
    intro i j hij
    apply killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero F L H (he i) (he j)
    intro h
    apply hij
    apply P.root.injective
    apply E.weightEquiv.injective
    rw [hnr, map_neg, wr, wr]
    ext t
    have := congrFun h t
    simp only [Pi.add_apply, Pi.zero_apply] at this
    simp only [LinearMap.neg_apply, Weight.toLinear_apply]
    linear_combination this
  have κhe : ∀ (t : H) j, κ (t : L) (e j) = 0 := by
    intro t j
    apply killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero F L H
      (toLieSubmodule_le_rootSpace_zero F L H (by simp : (t : L) ∈ H.toLieSubmodule)) (he j)
    rw [zero_add]
    exact fun h => w0 j h
  -- the basis
  let v : b.support ⊕ ι → L := Sum.elim (fun i => ((coroot (w i) : H) : L)) e
  let bH : Basis b.support F H := b.toCoweightBasis.map E.coweightEquiv.symm
  have hbH : ∀ i, bH i = coroot (w i) := fun i => by
    simp only [bH, Basis.map_apply, Base.toCoweightBasis_apply]; exact wc i
  have hvli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [v, Sum.elim_inl, Sum.elim_inr] at hg
    have h1 : ∀ j, g (Sum.inr j) = 0 := by
      intro j
      have h2 := congrArg (fun x => κ x (e (nn j))) hg
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, κhe, smul_zero, Finset.sum_const_zero, zero_add, map_zero,
        LinearMap.zero_apply] at h2
      rw [Finset.sum_eq_single j] at h2
      · exact (smul_eq_zero.mp h2).resolve_right (κ0 j)
      · intro k _ hk
        rw [κee k _ (fun h => hk ?_), smul_zero]
        have := congrArg (fun i => (nn i)) h
        simp only [nn_nn] at this
        exact this.symm
      · simp
    have h3 : ∑ i, g (Sum.inl i) • bH i = 0 := by
      simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at hg
      apply Subtype.val_injective
      simp only [hbH]
      push_cast
      exact hg
    have h4 := Fintype.linearIndependent_iff.mp bH.linearIndependent _ h3
    rintro (i | j)
    · exact h4 i
    · exact h1 j
  have hvsp : ⊤ ≤ Submodule.span F (range v) := by
    have hH : H.toSubmodule ≤ Submodule.span F (range v) := by
      intro x hx
      have h1 : (⟨x, hx⟩ : H) ∈ Submodule.span F (range bH) := by rw [bH.span_eq]; trivial
      have h2 := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) h1
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Sum.inl i, by simp only [v, Sum.elim_inl, hbH]; rfl⟩
    have h1 := cartan_sup_iSup_rootSpace_eq_top (K := F) (H := H) (L := L)
    have h2 := congrArg LieSubmodule.toSubmodule h1
    rw [LieSubmodule.top_toSubmodule] at h2
    rw [← h2, LieSubmodule.sup_toSubmodule]
    simp only [LieSubmodule.iSup_toSubmodule]
    refine sup_le hH (iSup₂_le fun χ hχ => ?_)
    let j : ι := E.indexEquiv.symm ⟨χ, by simpa using hχ⟩
    have hj : w j = χ := by simp [w, j]
    rw [← hj, toSubmodule_rootSpace_eq_span (w j) (w0 j) (e j) (he0 j) (he j),
      Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  have q1 : ∀ x y, ⁅hc x, hc y⁆ = 0 := by
    intro x y
    rw [hcH, hcH]
    have := trivial_lie_zero H H (E.coweightEquiv.symm (x : N)) (E.coweightEquiv.symm (y : N))
    exact congrArg Subtype.val this
  have q2 : ∀ i j, ⁅hc (P.corootSpanMem ℤ i), e j⁆ = p j i • e j := fun i j => by
    rw [hci, h_e, Int.cast_smul_eq_zsmul]
  have q3 : ∀ i j, P.root j = -P.root i → ⁅e i, e j⁆ = hc (P.corootSpanMem ℤ i) :=
    fun i j h => by rw [hci, e_neg i j h]
  have q4 : ∀ i j k, P.root k = P.root i + P.root j →
      ⁅e i, e j⁆ = ((P.chainBotCoeff i j : ℤ) + 1) • e k ∨
      ⁅e i, e j⁆ = (-((P.chainBotCoeff i j : ℤ) + 1)) • e k := by
    intro i j k h
    have := structure_const (P := P) (e := e) (h := fun i => ((coroot (w i) : H) : L)) he0 h_e
      e_neg e_add e_zero θ hθe κ κs κi κ0 i j k h
    refine this.imp (fun h => ?_) (fun h => ?_)
    · rw [h, ← Int.cast_smul_eq_zsmul F]; push_cast; rfl
    · rw [h, ← Int.cast_smul_eq_zsmul F]; push_cast; rfl
  have q5 : ∀ i : b.support, Basis.mk hvli hvsp (Sum.inl i) = hc (P.corootSpanMem ℤ i) :=
    fun i => by rw [Basis.mk_apply, hci]; rfl
  have q6 : ∀ i : ι, Basis.mk hvli hvsp (Sum.inr i) = e i := fun i => by
    rw [Basis.mk_apply]; rfl
  exact ⟨
    { h := hc
      e := e
      basis := Basis.mk hvli hvsp
      basis_inl := q5
      basis_inr := q6
      lie_h_h := q1
      lie_h_e := q2
      lie_e_neg := q3
      lie_e_e := q4
      lie_e_e_zero := e_zero }⟩

end Build

section Geck

open RootPairing.GeckConstruction

variable {ι F M N : Type*} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] [IsAlgClosed F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [P.IsRootSystem] (b : P.Base)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Conjugation by `ω`, on Geck's Lie algebra. -/
noncomputable def geckθ : lieAlgebra b →ₗ⁅F⁆ lieAlgebra b where
  toFun x := ⟨ωConj b x, ωConj_mem_of_mem x.2⟩
  map_add' x y := Subtype.ext (map_add (ωConj b) _ _)
  map_smul' t x := Subtype.ext (map_smul (ωConj b) t _)
  map_lie' {x y} := Subtype.ext ((ωConj b).map_lie _ _)

/-- Geck's Lie algebra has a Chevalley basis for the root system it was built from. -/
theorem geck_chevalleyBasis : Nonempty (ChevalleyBasis b F (lieAlgebra b)) := by
  refine exists_chevalleyBasis b (H := cartanSubalgebra' b) (equivRootSystem b) (geckθ b) ?_ ?_
  · intro t
    have ht : t ∈ Submodule.span F (range (h' (b := b))) := by
      rw [span_range_h'_eq_top]; trivial
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      apply Subtype.ext
      change ω b * h i * ω b = -h i
      rw [ω_mul_h, mul_assoc, ω_mul_ω, mul_one]
    | zero => simp
    | add x y _ _ hx hy =>
      have : ((x + y : cartanSubalgebra' b) : lieAlgebra b) = x + y := rfl
      rw [this, map_add, hx, hy]; abel
    | smul c x _ hx =>
      have : ((c • x : cartanSubalgebra' b) : lieAlgebra b) = c • (x : lieAlgebra b) := rfl
      rw [this, map_smul, hx, smul_neg]
  · intro x
    apply Subtype.ext
    exact (ωConj b).left_inv x

end Geck

end Coc33
