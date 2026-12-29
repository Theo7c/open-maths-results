import TRACE216.ExtLem

/-! A local ring with nilpotent maximal ideal and two independent socle elements is not Gorenstein. -/

open CategoryTheory Abelian IsLocalRing

set_option linter.unusedSectionVars false

namespace TRACE216

section
variable {S : Type} [CommRing S] [IsLocalRing S]

/-- all `Ext^i(-, S)` vanish -/
def Van (S : Type) [CommRing S] (i : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module S M], Subsingleton (ExtM S M S i)

/-- `S/m → S`, `1 ↦ a` for a socle element `a` -/
noncomputable def soc (a : S) (h : ∀ z ∈ maximalIdeal S, z * a = 0) : (S ⧸ maximalIdeal S) →ₗ[S] S :=
  (maximalIdeal S).liftQ (LinearMap.toSpanSingleton S S a) fun z hz => by simpa using h z hz

lemma soc_one (a : S) (h : ∀ z ∈ maximalIdeal S, z * a = 0) :
    soc a h (Submodule.Quotient.mk 1) = a := by
  change (1 : S) • a = a
  simp

lemma soc_inj (a : S) (ha : a ≠ 0) (h : ∀ z ∈ maximalIdeal S, z * a = 0) :
    Function.Injective (soc a h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  change r • a = 0 at hm
  rw [Submodule.Quotient.mk_eq_zero, mem_maximalIdeal, mem_nonunits_iff]
  intro hr
  exact ha (hr.smul_eq_zero.1 hm)

lemma emb (a : S) (ha : a ≠ 0) (h : ∀ z ∈ maximalIdeal S, z * a = 0)
    (M : Type) [AddCommGroup M] [Module S M] (hM : ∀ z ∈ maximalIdeal S, ∀ x : M, z • x = 0) :
    ∃ (ι : Type) (j : M →ₗ[S] (ι →₀ S)), Function.Injective j := by
  have hT : Module.IsTorsionBySet S M (maximalIdeal S : Set S) := fun x z => hM z z.2 x
  let _ : Module (S ⧸ maximalIdeal S) M := hT.module
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field _
  have : IsScalarTower S (S ⧸ maximalIdeal S) M := hT.isScalarTower
  let B := Module.Free.chooseBasis (S ⧸ maximalIdeal S) M
  refine ⟨_, Finsupp.mapRange.linearMap (soc a h) ∘ₗ B.repr.toLinearMap.restrictScalars S, ?_⟩
  exact (Finsupp.mapRange_injective _ (map_zero _) (soc_inj a ha h)).comp B.repr.injective

lemma van_sub {i : ℕ} (hv : Van S (i + 1 + 1)) {M F : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup F] [Module S F] [Module.Projective S F] (j : M →ₗ[S] F) (hj : Function.Injective j) :
    Subsingleton (ExtM S M S (i + 1)) := by
  have hs := sc_exact hj (LinearMap.exact_map_mkQ_range j) (Submodule.mkQ_surjective _)
  have : Projective (ModuleCat.of S F) := (IsProjective.iff_projective F).mp inferInstance
  have key : ∀ e : ExtM S M S (i + 1), e = 0 := fun e => by
    have := hv (F ⧸ LinearMap.range j)
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₁ hs (ModuleCat.of S S) e
      (add_comm 1 (i + 1)) (Subsingleton.elim (α := ExtM S (F ⧸ LinearMap.range j) S (i + 1 + 1)) _ _)
    rw [Ext.eq_zero_of_projective x, Ext.comp_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

lemma van_mid {i : ℕ} {M : Type} [AddCommGroup M] [Module S M] (N : Submodule S M)
    (h1 : Subsingleton (ExtM S N S i)) (h2 : Subsingleton (ExtM S (M ⧸ N) S i)) :
    Subsingleton (ExtM S M S i) := by
  have hs := sc_exact N.injective_subtype (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
  have key : ∀ e : ExtM S M S i, e = 0 := fun e => by
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₂ hs (ModuleCat.of S S) e
      (Subsingleton.elim (α := ExtM S N S i) _ _)
    rw [Subsingleton.elim (α := ExtM S (M ⧸ N) S i) x 0, Ext.comp_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

lemma van_nil (a : S) (ha : a ≠ 0) (h : ∀ z ∈ maximalIdeal S, z * a = 0) {i : ℕ}
    (hv : Van S (i + 1 + 1)) (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module S M],
    (∀ r ∈ maximalIdeal S ^ n, ∀ x : M, r • x = 0) → Subsingleton (ExtM S M S (i + 1)) := by
  induction n with
  | zero =>
    intro M _ _ hM
    obtain ⟨ι, j, hj⟩ := emb a ha h M fun z _ x => hM z (by simp) x
    exact van_sub hv j hj
  | succ n ih =>
    intro M _ _ hM
    let N : Submodule S M := maximalIdeal S • ⊤
    refine van_mid N (ih N ?_) ?_
    · rintro r hr ⟨x, hx⟩
      refine Subtype.ext ?_
      change r • x = 0
      refine Submodule.smul_induction_on hx (fun z hz y _ => ?_) (fun x y hx hy => ?_)
      · rw [smul_smul]; exact hM _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hz) y
      · rw [smul_add, hx, hy, add_zero]
    · obtain ⟨ι, j, hj⟩ := emb a ha h (M ⧸ N) fun z hz x => by
        obtain ⟨x, rfl⟩ := N.mkQ_surjective x
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul hz trivial
      exact van_sub hv j hj

theorem not_gor (n : ℕ) (hn : maximalIdeal S ^ n = ⊥) (a b : S) (ha : a ≠ 0)
    (hma : ∀ z ∈ maximalIdeal S, z * a = 0) (hmb : ∀ z ∈ maximalIdeal S, z * b = 0)
    (hb : ∀ s, s * a ≠ b) : ¬ IsGor S := by
  rintro ⟨k, hk⟩
  have h0 : Van S (k + 1) := fun M _ _ => hk.subsingleton _ _ _ le_rfl _
  have h1 : ∀ k, Van S (k + 1) → Van S 1 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun hv => ih fun M _ _ => van_nil a ha hma hv n M (by simp [hn])
  have h2 := h1 k h0 (S ⧸ LinearMap.range (soc a hma))
  obtain ⟨H, hH⟩ := (cl_eq_zero (soc_inj a ha hma) (LinearMap.exact_map_mkQ_range (soc a hma))
    (Submodule.mkQ_surjective _) (soc b hmb)).1 (Subsingleton.elim _ _)
  have h3 := LinearMap.congr_fun hH (Submodule.Quotient.mk 1)
  rw [LinearMap.comp_apply, soc_one, soc_one] at h3
  refine hb (H 1) ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, h3]

end
end TRACE216
