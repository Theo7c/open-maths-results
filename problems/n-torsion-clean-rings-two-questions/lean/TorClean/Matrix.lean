import TorClean.Defs

/-! # Proposition 5: every matrix over a finite field is an idempotent plus a unit
of bounded order -/

namespace TorClean

open Polynomial Module

section Exponent

variable (F : Type*) [Field F] [Fintype F]

/-- `t = 2` if the characteristic is 2 or 3, and `1` otherwise. -/
noncomputable def tExp : ℕ := if ringChar F ≤ 3 then 2 else 1

/-- The exponent `N = (q - 1) p^t`. -/
noncomputable def bigN : ℕ := (Fintype.card F - 1) * ringChar F ^ tExp F

theorem bigN_pos : 0 < bigN F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  exact Nat.mul_pos (by omega) (pow_pos hp.pos _)

theorem four_le : 4 ≤ ringChar F ^ tExp F := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have h2 := hp.two_le
  unfold tExp
  split
  · calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_left h2 2
  · rw [pow_one]; omega

theorem X_pow_bigN_sub_one :
    (X ^ bigN F - 1 : F[X]) = (X ^ (Fintype.card F - 1) - 1) ^ (ringChar F ^ tExp F) := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [sub_pow_char_pow, one_pow, ← pow_mul, bigN]

/-- A product of at most four factors `X - λ`, `λ ≠ 0`, divides `X^N - 1`. -/
theorem prod_dvd (l : List F) (hl : l.length ≤ 4) (h0 : ∀ a ∈ l, a ≠ 0) :
    (l.map (fun a => X - C a)).prod ∣ (X ^ bigN F - 1 : F[X]) := by
  have key : ∀ l : List F, (∀ a ∈ l, a ≠ 0) →
      (l.map (fun a => X - C a)).prod ∣ (X ^ (Fintype.card F - 1) - 1 : F[X]) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
      rw [dvd_iff_isRoot]
      simp [FiniteField.pow_card_sub_one_eq_one a (h a List.mem_cons_self)]
  rw [X_pow_bigN_sub_one]
  exact (key l h0).trans (pow_dvd_pow _ (hl.trans (four_le F)))

theorem pow_bigN_eq_one {A : Type*} [Ring A] [Algebra F A] (U : A) (l : List F)
    (hl : l.length ≤ 4) (h0 : ∀ a ∈ l, a ≠ 0)
    (hU : aeval U (l.map (fun a => X - C a)).prod = 0) : U ^ bigN F = 1 := by
  obtain ⟨g, hg⟩ := prod_dvd F l hl h0
  have := congrArg (aeval U) hg
  rw [map_mul, hU, zero_mul, map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at this
  exact this

end Exponent

/-- `T = E + U` with `E` idempotent and `U ^ N = 1`. -/
def Splits {A : Type*} [Ring A] (N : ℕ) (T : A) : Prop :=
  ∃ E U : A, E * E = E ∧ U ^ N = 1 ∧ T = E + U

theorem Splits.map {A B : Type*} [Ring A] [Ring B] {N : ℕ} {T : A} (h : Splits N T)
    (f : A →+* B) : Splits N (f T) := by
  obtain ⟨E, U, hE, hU, rfl⟩ := h
  exact ⟨f E, f U, by rw [← map_mul, hE], by rw [← map_pow, hU, map_one], map_add _ _ _⟩

/-! ## The construction for a companion matrix of size at least 2 -/

section Companion

variable {F : Type*} [Field F]

/-- `E` links basis vector `j` to `j + 1`. -/
def ELink (k j : ℕ) : Prop :=
  j + 1 < k ∧ (if k % 2 = 1 then j % 2 = 1 else (k = 2 ∨ (j % 2 = 0 ∧ 2 ≤ j)))

/-- `U` links basis vector `j` to `j + 1`. -/
def ULink (k j : ℕ) : Prop := j + 1 < k - 1 ∧ ¬ ELink k j

instance (k j : ℕ) : Decidable (ELink k j) := by unfold ELink; infer_instance
instance (k j : ℕ) : Decidable (ULink k j) := by unfold ULink; infer_instance

theorem eLink_succ {k j : ℕ} (h : ELink k j) : ¬ ELink k (j + 1) := by
  unfold ELink at *; split_ifs at * <;> omega

theorem eLink_last {k : ℕ} (hk : 2 ≤ k) : ELink k (k - 2) := by
  unfold ELink; split <;> omega

theorem link_cases {k j : ℕ} (h : j + 1 < k) :
    (ELink k j ∧ ¬ ULink k j) ∨ (¬ ELink k j ∧ ULink k j) := by
  by_cases he : ELink k j
  · exact Or.inl ⟨he, fun h' => h'.2 he⟩
  · refine Or.inr ⟨he, ?_, he⟩
    by_contra hc
    have : j = k - 2 := by omega
    subst this
    exact he (eLink_last (by omega))

theorem no_three {k j : ℕ} (h1 : ULink k j) (h2 : ULink k (j + 1)) (h3 : ULink k (j + 2)) :
    False := by
  have key : ∀ i, ULink k i → i + 1 < k - 1 ∧ (k % 2 = 1 → i % 2 = 0) ∧
      (k % 2 = 0 → i % 2 = 1 ∨ i = 0) := by
    intro i ⟨hi, hne⟩
    refine ⟨hi, fun hk => ?_, fun hk => ?_⟩
    · by_contra h
      exact hne ⟨by omega, by rw [if_pos hk]; omega⟩
    · by_contra h
      exact hne ⟨by omega, by rw [if_neg (by omega)]; omega⟩
  have a := key _ h1
  have b := key _ h2
  have c := key _ h3
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> omega

/-- Diagonal entry of `E`. -/
def eDiag (k : ℕ) (ε : F) (j : ℕ) : F :=
  if ELink k j then 0 else if 0 < j ∧ ELink k (j - 1) then 1 else if j = 0 then ε else 0

/-- Diagonal entry of `U` away from the last place. -/
def uDiag (v : F) (j : ℕ) : F := if j = 0 then v else 1

/-- Diagonal entry of `E + U`. -/
def dg (k : ℕ) (ε v u : F) (j : ℕ) : F :=
  eDiag k ε j + if j = k - 1 then u else uDiag v j

/-- The cyclic basis: `∏_{i<j} (X - d_i)`. -/
noncomputable def gp (d : ℕ → F) (j : ℕ) : F[X] := ∏ i ∈ Finset.range j, (X - C (d i))

theorem gp_monic (d : ℕ → F) (j : ℕ) : (gp d j).Monic := monic_prod_X_sub_C _ _

theorem gp_natDegree (d : ℕ → F) (j : ℕ) : (gp d j).natDegree = j := by
  rw [gp, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

noncomputable def gpSeq (d : ℕ → F) : Polynomial.Sequence F where
  elems' := gp d
  degree_eq' j := by
    rw [degree_eq_natDegree (gp_monic d j).ne_zero, gp_natDegree]

theorem gp_li (d : ℕ → F) (k : ℕ) : LinearIndependent F (fun j : Fin k => gp d j) :=
  (gpSeq d).linearIndependent.comp _ Fin.val_injective

theorem degreeLT_le_span (d : ℕ → F) (m : ℕ) :
    degreeLT F m ≤ Submodule.span F (Set.range fun j : Fin m => gp d j) := by
  have hle : Submodule.span F (Set.range fun j : Fin m => gp d j) ≤ degreeLT F m := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree (gp_monic d j).ne_zero,
      gp_natDegree]
    exact_mod_cast j.2
  have : FiniteDimensional F (degreeLT F m) :=
    Module.Finite.equiv (degreeLTEquiv F m).symm
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).ge
  rw [(degreeLTEquiv F m).finrank_eq, finrank_fin_fun, finrank_span_eq_card (gp_li d m),
    Fintype.card_fin]

/-- With `u`, `v`, `ε` chosen so that the traces agree, multiplication by `X` on
`F[X]/(f)` splits. -/
theorem splits_of_trace [Fintype F] {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (hk2 : 2 ≤ k) (ε v u : F) (hε : ε = 0 ∨ ε = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (hv1 : k ≠ 2 → v = 1)
    (htr : ∑ i ∈ Finset.range k, dg k ε v u i = -f.coeff (k - 1)) :
    Splits (bigN F) (LinearMap.mulLeft F (AdjoinRoot.root f)) := by
  set d := dg k ε v u with hd
  let G : ℕ → AdjoinRoot f := fun j => AdjoinRoot.mk f (gp d j)
  have hf0 : f ≠ 0 := hf.ne_zero
  have hli : LinearIndependent F (fun j : Fin k => G j) := by
    have := (gp_li d k).map (f := (AdjoinRoot.mkₐ f).toLinearMap.restrictScalars F) ?_
    · exact this
    · rw [Submodule.disjoint_def]
      intro x hx hker
      have hx' : x ∈ degreeLT F k := by
        refine Submodule.span_le.2 ?_ hx
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree (gp_monic d j).ne_zero,
          gp_natDegree]
        exact_mod_cast j.2
      have hdvd : f ∣ x := AdjoinRoot.mk_eq_zero.1 hker
      refine eq_zero_of_dvd_of_degree_lt hdvd ?_
      rw [degree_eq_natDegree hf0, hk]
      exact mem_degreeLT.1 hx'
  have hfin : finrank F (AdjoinRoot f) = k := by
    rw [(AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim, hk]
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let B : Basis (Fin k) F (AdjoinRoot f) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])
  have hB : ∀ j : Fin k, B j = G j := fun j => by
    simp [B]
  have hstep : ∀ j, AdjoinRoot.root f * G j = G (j + 1) + d j • G j := by
    intro j
    simp only [G, gp, Finset.prod_range_succ, map_mul, map_sub, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    ring
  -- the remainder in the last column
  obtain ⟨w, hw⟩ : ∃ w ∈ Submodule.span F (Set.range fun j : Fin (k - 1) => G j),
      G k = w := by
    refine ⟨G k, ?_, rfl⟩
    have hdeg : gp d k - f ∈ degreeLT F (k - 1) := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, sub_eq_zero]
      rcases lt_trichotomy m k with h | h | h
      · have hm' : m = k - 1 := by omega
        have h1 : (gp d k).coeff (k - 1) = -∑ i ∈ Finset.range k, d i := by
          have := prod_X_sub_C_coeff_card_pred (Finset.range k) d
            (by rw [Finset.card_range]; omega)
          rwa [Finset.card_range] at this
        rw [hm', h1, htr, neg_neg]
      · have h1 := (gp_monic d k).coeff_natDegree
        rw [gp_natDegree] at h1
        have h2 := hf.coeff_natDegree
        rw [hk] at h2
        rw [h, h1, h2]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [gp_natDegree]; exact h),
          coeff_eq_zero_of_natDegree_lt (by rw [hk]; exact h)]
    have hmem := degreeLT_le_span d (k - 1) hdeg
    have himg := Submodule.mem_map_of_mem
      (f := (AdjoinRoot.mkₐ f).toLinearMap.restrictScalars F) hmem
    rw [Submodule.map_span, ← Set.range_comp] at himg
    have hGk : (AdjoinRoot.mkₐ f).toLinearMap.restrictScalars F (gp d k - f) = G k := by
      change AdjoinRoot.mk f (gp d k - f) = G k
      rw [map_sub, AdjoinRoot.mk_self, sub_zero]
    rw [hGk] at himg
    exact himg
  obtain ⟨hwmem, hGk⟩ := hw
  -- the two matrices
  let eImg : ℕ → AdjoinRoot f := fun j =>
    if ELink k j then G (j + 1) else if 0 < j ∧ ELink k (j - 1) then G j
    else if j = 0 then ε • G j else 0
  let uImg : ℕ → AdjoinRoot f := fun j =>
    if j = k - 1 then u • G j + w
    else uDiag v j • G j + if ULink k j then G (j + 1) else 0
  let E : Module.End F (AdjoinRoot f) := B.constr F fun j => eImg j
  let U : Module.End F (AdjoinRoot f) := B.constr F fun j => uImg j
  have hE : ∀ j, j < k → E (G j) = eImg j := fun j hj => by
    have := B.constr_basis F (fun j : Fin k => eImg j) ⟨j, hj⟩
    rwa [hB] at this
  have hU : ∀ j, j < k → U (G j) = uImg j := fun j hj => by
    have := B.constr_basis F (fun j : Fin k => uImg j) ⟨j, hj⟩
    rwa [hB] at this
  refine ⟨E, U, ?_, ?_, ?_⟩
  · -- idempotent
    refine B.ext fun ⟨j, hj⟩ => ?_
    rw [hB, Module.End.mul_apply]
    change E (E (G j)) = E (G j)
    rw [hE j hj]
    by_cases h1 : ELink k j
    · have h2 : ¬ ELink k (j + 1) := eLink_succ h1
      have h3 : eImg j = G (j + 1) := if_pos h1
      rw [h3, hE _ h1.1]
      simp only [eImg, if_neg h2]
      rw [if_pos ⟨Nat.succ_pos j, by simpa using h1⟩]
    · by_cases h2 : 0 < j ∧ ELink k (j - 1)
      · have h3 : eImg j = G j := by simp only [eImg, if_neg h1, if_pos h2]
        rw [h3, hE j hj, h3]
      · by_cases h4 : j = 0
        · have h3 : eImg j = ε • G j := by simp only [eImg, if_neg h1, if_neg h2, if_pos h4]
          rw [h3, map_smul, hE j hj, h3, smul_smul]
          rcases hε with h | h <;> simp [h]
        · have h3 : eImg j = 0 := by simp only [eImg, if_neg h1, if_neg h2, if_neg h4]
          rw [h3, map_zero]
  · -- order
    have hlow : ∀ j, j < k - 1 → U (G j) = uDiag v j • G j + if ULink k j then G (j + 1) else 0 :=
      fun j hj => by
        rw [hU j (by omega)]
        simp only [uImg, if_neg (show j ≠ k - 1 by omega)]
    set W := Submodule.span F (Set.range fun j : Fin (k - 1) => G j) with hW
    have hGW : ∀ j, j < k - 1 → G j ∈ W := fun j hj =>
      Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have hmap : ∀ x, (U - algebraMap F _ u) x ∈ W := by
      have : LinearMap.range (U - algebraMap F (Module.End F (AdjoinRoot f)) u) ≤ W := by
        rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
        rw [hB, SetLike.mem_coe, LinearMap.sub_apply, Module.algebraMap_end_apply]
        change U (G j) - u • G j ∈ W
        by_cases h : j = k - 1
        · rw [hU j hj]
          simp only [uImg, if_pos h, add_sub_cancel_left]
          exact hwmem
        · have hj' : j < k - 1 := by omega
          rw [hlow j hj']
          refine sub_mem (add_mem (W.smul_mem _ (hGW j hj')) ?_) (W.smul_mem _ (hGW j hj'))
          split
          next h' => exact hGW _ h'.1
          next => exact zero_mem _
      exact fun x => this (LinearMap.mem_range_self _ x)
    by_cases h2 : k = 2
    · refine pow_bigN_eq_one F U [v, u] (by simp) (by simp [hv, hu]) ?_
      have h0 : (U - algebraMap F _ v) (G 0) = 0 := by
        rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hlow 0 (by omega),
          if_neg (fun h : ULink k 0 => by have := h.1; omega)]
        simp [uDiag]
      have hvW : ∀ x ∈ W, (U - algebraMap F _ v) x = 0 := by
        intro x hx
        have : W ≤ LinearMap.ker (U - algebraMap F (Module.End F (AdjoinRoot f)) v) := by
          rw [hW, Submodule.span_le]
          rintro _ ⟨⟨j, hj⟩, rfl⟩
          have : j = 0 := by omega
          subst this
          exact h0
        exact this hx
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
        map_sub, aeval_X, aeval_C]
      exact LinearMap.ext fun x => hvW _ (hmap x)
    · have hv' : v = 1 := hv1 h2
      refine pow_bigN_eq_one F U [1, 1, 1, u] (by simp) (by simp [hu]) ?_
      set M : Module.End F (AdjoinRoot f) := U - 1 with hM
      have hMG : ∀ j, j < k - 1 → M (G j) = if ULink k j then G (j + 1) else 0 := by
        intro j hj
        rw [hM, LinearMap.sub_apply, Module.End.one_apply, hlow j hj]
        have : uDiag v j = 1 := by unfold uDiag; split <;> simp [hv']
        rw [this, one_smul, add_sub_cancel_left]
      have h3 : ∀ j, j < k - 1 → M (M (M (G j))) = 0 := by
        intro j hj
        rw [hMG j hj]
        split
        next a =>
          rw [hMG _ a.1]
          split
          next b =>
            rw [hMG _ b.1, if_neg (fun c => no_three a b c)]
          next => rw [map_zero]
        next => rw [map_zero, map_zero]
      have hW3 : ∀ x ∈ W, M (M (M x)) = 0 := by
        intro x hx
        have : W ≤ LinearMap.ker (M * M * M) := by
          rw [hW, Submodule.span_le]
          rintro _ ⟨⟨j, hj⟩, rfl⟩
          exact h3 j hj
        exact this hx
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
        map_sub, aeval_X, aeval_C, map_one]
      exact LinearMap.ext fun x => hW3 _ (hmap x)
  · -- the sum is multiplication by the root
    refine B.ext fun ⟨j, hj⟩ => ?_
    rw [hB, LinearMap.add_apply, LinearMap.mulLeft_apply]
    change _ = E (G j) + U (G j)
    rw [hstep, hE j hj, hU j hj]
    by_cases hlast : j = k - 1
    · have h1 : ¬ ELink k j := fun h => by have := h.1; omega
      have h2 : 0 < j ∧ ELink k (j - 1) := by
        refine ⟨by omega, ?_⟩
        have : j - 1 = k - 2 := by omega
        rw [this]; exact eLink_last hk2
      have hj1 : j + 1 = k := by omega
      have hdj : d j = 1 + u := by
        rw [hd]; simp only [dg, eDiag, if_neg h1, if_pos h2, if_pos hlast]
      simp only [eImg, uImg, if_neg h1, if_pos h2, if_pos hlast]
      rw [hj1, hGk, hdj, add_smul, one_smul]
      abel
    · have hj1 : j + 1 < k := by omega
      have hdj : d j = eDiag k ε j + uDiag v j := by
        rw [hd]; simp only [dg, if_neg hlast]
      simp only [uImg, if_neg hlast]
      rcases link_cases hj1 with ⟨he, hun⟩ | ⟨he, hul⟩
      · have h0 : eDiag k ε j = 0 := if_pos he
        simp only [eImg, if_pos he, if_neg hun]
        rw [hdj, h0, zero_add, add_zero]
      · have h0 : eImg j = eDiag k ε j • G j := by
          simp only [eImg, eDiag, if_neg he]
          split
          · rw [one_smul]
          · split
            · rfl
            · rw [zero_smul]
        rw [h0, if_pos hul, hdj, add_smul]
        abel

end Companion

section Cyclic

variable {F : Type*} [Field F] [Fintype F]

/-- Proposition 5 for one companion matrix. -/
theorem splits_mul_root {f : F[X]} (hf : f.Monic) :
    Splits (bigN F) (LinearMap.mulLeft F (AdjoinRoot.root f)) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, f.natDegree = k := ⟨_, rfl⟩
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hN : ∀ a : F, a ≠ 0 → a ^ bigN F = 1 := fun a ha => by
    rw [bigN, pow_mul, FiniteField.pow_card_sub_one_eq_one a ha, one_pow]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · have : f = 1 := hf.natDegree_eq_zero.1 hk
      have : Subsingleton (AdjoinRoot f) := by
        refine subsingleton_of_zero_eq_one ?_
        rw [← map_one (AdjoinRoot.mk f), eq_comm, AdjoinRoot.mk_eq_zero, this]
      exact ⟨0, 1, zero_mul _, one_pow _, Subsingleton.elim _ _⟩
    · have hroot : AdjoinRoot.root f = AdjoinRoot.of f (-f.coeff 0) := by
        have h : AdjoinRoot.mk f (X + C (f.coeff 0)) = 0 := by
          rw [← hf.eq_X_add_C hk]; exact AdjoinRoot.mk_self
        rw [map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left h
      have hT : LinearMap.mulLeft F (AdjoinRoot.root f)
          = algebraMap F (Module.End F (AdjoinRoot f)) (-f.coeff 0) := by
        refine LinearMap.ext fun x => ?_
        rw [LinearMap.mulLeft_apply, hroot, Module.algebraMap_end_apply, Algebra.smul_def,
          AdjoinRoot.algebraMap_eq]
      rw [hT]
      refine Splits.map (A := F) ?_ (algebraMap F (Module.End F (AdjoinRoot f)))
      by_cases ha : -f.coeff 0 = 0
      · refine ⟨1, -1, one_mul _, hN _ (neg_ne_zero.2 one_ne_zero), ?_⟩
        rw [ha, add_neg_cancel]
      · exact ⟨0, -f.coeff 0, zero_mul _, hN _ ha, (zero_add _).symm⟩
  · set τ := -f.coeff (k - 1) with hτ
    by_cases h2 : k = 2
    · have hsum : ∀ v u : F, ∑ i ∈ Finset.range k, dg k 0 v u i = 1 + v + u := by
        intro v u
        have h0 : ELink 2 0 := by decide
        have h1 : ¬ ELink 2 1 := by decide
        subst h2
        simp [Finset.sum_range_succ, dg, eDiag, uDiag, h0, h1]
        ring
      have key : ∀ v u : F, v ≠ 0 → u ≠ 0 → v + u = τ - 1 →
          Splits (bigN F) (LinearMap.mulLeft F (AdjoinRoot.root f)) := by
        intro v u hv hu hvu
        refine splits_of_trace hf hk hk2 0 v u (Or.inl rfl) hu hv (fun h => absurd h2 h) ?_
        rw [hsum, ← hτ]; linear_combination hvu
      by_cases hex : ∃ v : F, v ≠ 0 ∧ v ≠ τ - 1
      · obtain ⟨v, hv, hvs⟩ := hex
        exact key v (τ - 1 - v) hv (sub_ne_zero.2 hvs.symm) (by ring)
      · push Not at hex
        have hτ1 : τ - 1 = 1 := (hex 1 one_ne_zero).symm
        have hall : ∀ x : F, x = 0 ∨ x = 1 := fun x => by
          by_cases hx : x = 0
          · exact Or.inl hx
          · exact Or.inr ((hex x hx).trans hτ1)
        have h11 : (1 : F) + 1 = 0 := by
          rcases hall (1 + 1) with h | h
          · exact h
          · exact absurd (add_left_cancel (h.trans (add_zero 1).symm)) one_ne_zero
        -- here `q = 2` and the trace is zero, so `f = X ^ 2 + f₀`
        have h1 : f.coeff 1 = 0 := by
          have hτ0 : τ = 0 := by linear_combination hτ1 + h11
          rw [hτ, h2] at hτ0
          exact neg_eq_zero.1 hτ0
        set T := LinearMap.mulLeft F (AdjoinRoot.root f) with hT
        set A := algebraMap F (Module.End F (AdjoinRoot f)) with hA
        have h2A : (2 : Module.End F (AdjoinRoot f)) = 0 := by
          rw [← one_add_one_eq_two, ← map_one A, ← map_add, h11, map_zero]
        have hTT : T * T = A (f.coeff 0) := by
          have hf2 : f = X ^ 2 + C (f.coeff 0) := by
            conv_lhs => rw [hf.as_sum, hk, h2]
            simp [Finset.sum_range_succ, h1, add_comm]
          have hr : AdjoinRoot.mk f (X ^ 2 + C (f.coeff 0)) = 0 := by
            rw [← hf2]; exact AdjoinRoot.mk_self
          rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hr
          have hneg : -f.coeff 0 = f.coeff 0 := by
            refine neg_eq_of_add_eq_zero_left ?_
            rw [← two_mul, ← one_add_one_eq_two, h11, zero_mul]
          have hr2 : AdjoinRoot.root f * AdjoinRoot.root f = AdjoinRoot.of f (f.coeff 0) := by
            rw [← hneg, map_neg, ← pow_two]; exact eq_neg_of_add_eq_zero_left hr
          refine LinearMap.ext fun x => ?_
          rw [Module.End.mul_apply, hA, Module.algebraMap_end_apply, hT,
            LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, hr2,
            Algebra.smul_def, AdjoinRoot.algebraMap_eq]
        have hsq : ∀ U : Module.End F (AdjoinRoot f), (U - 1) * (U - 1) = 0 → U ^ bigN F = 1 := by
          intro U hU
          refine pow_bigN_eq_one F U [1, 1] (by simp) (by simp) ?_
          simpa using hU
        rcases hall (f.coeff 0) with h0 | h0
        · refine ⟨1, T - 1, one_mul _, hsq _ ?_, (add_sub_cancel _ _).symm⟩
          rw [h0, map_zero] at hTT
          rw [sub_sub, one_add_one_eq_two, h2A, sub_zero, hTT]
        · refine ⟨0, T, zero_mul _, hsq _ ?_, (zero_add _).symm⟩
          rw [h0, map_one] at hTT
          have : (T - 1) * (T - 1) = T * T - 2 * T + 1 := by
            rw [two_mul, sub_mul, mul_sub, mul_sub]
            simp only [mul_one, one_mul]
            abel
          rw [this, hTT, h2A, zero_mul, sub_zero, one_add_one_eq_two, h2A]
    · have hk3 : 3 ≤ k := by omega
      set C0 : F := ∑ i ∈ Finset.range k, dg k (0 : F) 1 0 i with hC0
      have hsum : ∀ ε u : F, ∑ i ∈ Finset.range k, dg k ε 1 u i = C0 + ε + u := by
        intro ε u
        have hE0 : ¬ ELink k 0 := by
          unfold ELink; split <;> omega
        have hd : ∀ i ∈ Finset.range k, dg k ε 1 u i
            = dg k (0 : F) 1 0 i + (if i = 0 then ε else 0) + (if i = k - 1 then u else 0) := by
          intro i _
          by_cases h0 : i = 0
          · subst h0
            have : (0 : ℕ) ≠ k - 1 := by omega
            simp [dg, eDiag, uDiag, hE0, this, add_comm]
          · have he : eDiag k ε i = eDiag k (0 : F) i := by simp [eDiag, h0]
            by_cases hl : i = k - 1
            · have h5 : k - 1 ≠ 0 := by omega
              rw [hl] at he ⊢
              simp [dg, he, h5]
            · simp [dg, he, hl, h0]
        rw [Finset.sum_congr rfl hd, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)),
          if_pos (Finset.mem_range.2 (by omega)), hC0]
      have key : ∀ ε u : F, (ε = 0 ∨ ε = 1) → u ≠ 0 → ε + u = τ - C0 →
          Splits (bigN F) (LinearMap.mulLeft F (AdjoinRoot.root f)) := by
        intro ε u hε hu h
        refine splits_of_trace hf hk hk2 ε 1 u hε hu one_ne_zero (fun _ => rfl) ?_
        rw [hsum, ← hτ]; linear_combination h
      by_cases hs : τ - C0 = 0
      · exact key 1 (-1) (Or.inr rfl) (neg_ne_zero.2 one_ne_zero) (by rw [hs, add_neg_cancel])
      · exact key 0 (τ - C0) (Or.inl rfl) hs (zero_add _)

end Cyclic

end TorClean
