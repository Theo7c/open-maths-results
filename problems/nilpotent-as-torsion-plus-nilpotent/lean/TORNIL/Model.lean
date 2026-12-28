import TORNIL.Defs

/-! The model of paper section 2: chains `v l 0` (the paper's `x`), `v l j` with `1 ≤ j < k l`
(the paper's `w`, at level `j + 1`), and the operators `A`, `N`, `T = A - N`. -/

namespace TORNIL
open Module

/-- One nilpotent Jordan block of size `r + 1` and zero blocks indexed by `σ`. -/
def JZ (F : Type*) [Field F] (r : ℕ) (σ : Type*) : Matrix (Fin (r + 1) ⊕ σ) (Fin (r + 1) ⊕ σ) F
  | .inl i, .inl j => if i.val = j.val + 1 then 1 else 0
  | _, _ => 0

section model
variable (F : Type*) [Field F] (r : ℕ) (k : ℕ → ℕ)

abbrev Idx := Σ l : Fin r, Fin (k l)
abbrev W := Idx r k → F

variable {r k}
/-- Basis vectors, zero outside the index range. -/
def v (l j : ℕ) : W F r k :=
  if h : l < r ∧ j < k l then Pi.single ⟨⟨l, h.1⟩, ⟨j, h.2⟩⟩ 1 else 0

variable {F}
noncomputable def L (g : ℕ → ℕ → W F r k) : End F (W F r k) :=
  (Pi.basisFun F (Idx r k)).constr F (fun p => g p.1 p.2)

lemma v_of_le {l j : ℕ} (h : ¬ (l < r ∧ j < k l)) : (v F l j : W F r k) = 0 := dite_eq_right h

lemma v_idx (p : Idx r k) : (v F p.1 p.2 : W F r k) = Pi.basisFun F (Idx r k) p := by
  rcases p with ⟨⟨l, hl⟩, ⟨j, hj⟩⟩
  simp [v, hl, show j < k l from hj]

lemma L_v (g : ℕ → ℕ → W F r k) {l j : ℕ} (hl : l < r) (hj : j < k l) :
    L g (v F l j) = g l j := by
  have := v_idx (F := F) (⟨⟨l, hl⟩, ⟨j, hj⟩⟩ : Idx r k)
  simp only at this
  rw [this, L, Basis.constr_basis]

lemma top_v (P : Submodule F (W F r k)) (h : ∀ l j, l < r → j < k l → v F l j ∈ P) : P = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun F (Idx r k)).span_eq, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  rw [← v_idx]; exact h _ _ p.1.2 p.2.2

lemma ext_v {f g : End F (W F r k)} (h : ∀ l j, l < r → j < k l → f (v F l j) = g (v F l j)) :
    f = g := by
  have := top_v (LinearMap.eqLocus f g) h
  exact LinearMap.eqLocus_eq_top.1 this

variable (F r k) in
noncomputable def opA : End F (W F r k) :=
  L fun l j => if j = 0 then v F (l + 1) 0 else if j + 1 = k l then v F l 0 else 0

noncomputable def opN (y : ℕ → W F r k) : End F (W F r k) :=
  L fun l j => if j = 0 then - y l else - v F l (j + 1)

noncomputable def opT (y : ℕ → W F r k) : End F (W F r k) := opA F r k - opN y

variable {y : ℕ → W F r k}

lemma T_x {l : ℕ} (hl : l < r) (h : 0 < k l) : opT y (v F l 0) = v F (l + 1) 0 + y l := by
  simp [opT, opA, opN, L_v _ hl h]

lemma T_w {l j : ℕ} (hl : l < r) (hj : 1 ≤ j) (h : j + 1 < k l) :
    opT y (v F l j) = v F l (j + 1) := by
  have h0 : j ≠ 0 := by omega
  have h1 : j + 1 ≠ k l := by omega
  simp [opT, opA, opN, L_v _ hl (show j < k l by omega), h0, h1]

lemma T_last {l j : ℕ} (hl : l < r) (hj : 1 ≤ j) (h : j + 1 = k l) :
    opT y (v F l j) = v F l 0 := by
  have h0 : j ≠ 0 := by omega
  simp [opT, opA, opN, L_v _ hl (show j < k l by omega), h0, h, v_of_le (F := F) (r := r)
    (show ¬ (l < r ∧ k l < k l) by omega)]

variable (F r k) in
/-- Vectors of level at least `m`. -/
def Lev (m : ℕ) : Submodule F (W F r k) := Submodule.span F {w | ∃ l j, m ≤ j ∧ w = v F l j}

lemma v_mem_Lev {m l j : ℕ} (h : m ≤ j) : (v F l j : W F r k) ∈ Lev F r k m :=
  Submodule.subset_span ⟨l, j, h, rfl⟩

lemma N_pow {K : ℕ} (hK : ∀ l, l < r → k l ≤ K) (hy : ∀ l, y l ∈ Lev F r k 1) :
    (opN y) ^ K = 0 := by
  have step : ∀ m, Lev F r k m ≤ (Lev F r k (m + 1)).comap (opN y) := by
    intro m
    rw [Lev, Submodule.span_le]
    rintro _ ⟨l, j, hj, rfl⟩
    by_cases h : l < r ∧ j < k l
    · simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe]
      rw [opN, L_v _ h.1 h.2]
      split_ifs with h0
      · obtain rfl : m = 0 := by omega
        exact neg_mem (hy l)
      · exact neg_mem (v_mem_Lev (by omega))
    · rw [v_of_le h]; exact zero_mem _
  have h2 : ∀ m l j, ((opN y) ^ m) (v F l j) ∈ Lev F r k m := by
    intro m l j
    induction m with
    | zero => exact v_mem_Lev (Nat.zero_le _)
    | succ m ih => rw [pow_succ']; exact step m ih
  have h3 : Lev F r k K = ⊥ := by
    rw [eq_bot_iff, Lev, Submodule.span_le]
    rintro _ ⟨l, j, hj, rfl⟩
    have : ¬ (l < r ∧ j < k l) := fun h => by have := hK l h.1; omega
    simp [v_of_le this]
  refine ext_v fun l j _ _ => ?_
  have := h2 K l j
  rw [h3, Submodule.mem_bot] at this
  simpa using this

/-- Paper (a): `A` is one Jordan block of size `r + 1` plus zero blocks. -/
theorem exists_basis {σ : Type*} [Fintype σ] [DecidableEq σ] (hr : 1 ≤ r) (h0 : 2 ≤ k 0)
    (hk : ∀ l, l < r → 1 ≤ k l) (hσ : Fintype.card σ + (r + 1) = ∑ l : Fin r, k l) :
    ∃ c : Basis (Fin (r + 1) ⊕ σ) F (W F r k), LinearMap.toMatrix c c (opA F r k) = JZ F r σ := by
  classical
  let ψ : Fin (r + 1) → Idx r k := Fin.cases ⟨⟨0, hr⟩, ⟨k 0 - 1, by simp only; omega⟩⟩
    (fun l => ⟨l, ⟨0, hk l l.2⟩⟩)
  have hψ : Function.Injective ψ := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simp
    · intro h
      simp only [ψ, Fin.cases_zero, Fin.cases_succ] at h
      have h1 := congrArg (fun p : Idx r k => (p.2 : ℕ)) h
      simp only at h1; omega
    · intro h
      simp only [ψ, Fin.cases_zero, Fin.cases_succ] at h
      have h1 := congrArg (fun p : Idx r k => (p.2 : ℕ)) h
      simp only at h1; omega
    · intro h
      simp only [ψ, Fin.cases_succ] at h
      have h1 : a = b := congrArg (fun p : Idx r k => p.1) h
      rw [h1]
  have hcard : Fintype.card σ = Fintype.card ((Set.range ψ)ᶜ : Set (Idx r k)) := by
    have h1 := Fintype.card_congr (Equiv.Set.sumCompl (Set.range ψ))
    rw [Fintype.card_sum, Set.card_range_of_injective hψ, Fintype.card_fin, Fintype.card_sigma] at h1
    simp only [Fintype.card_fin] at h1
    omega
  let z := Fintype.equivOfCardEq hcard
  let q : Idx r k → W F r k := fun p => v F p.1 p.2 -
      if (p.2 : ℕ) + 1 = k p.1 then v F (p.1 - 1) 0 else 0
  let c : Fin (r + 1) ⊕ σ → W F r k := Sum.elim
    (fun i => if i.val = 0 then v F 0 (k 0 - 1) else v F (i.val - 1) 0)
    (fun x => q (z x).1)
  have hx : ∀ l, l < r → (v F l 0 : W F r k) ∈ Submodule.span F (Set.range c) := fun l hl =>
    Submodule.subset_span ⟨.inl ⟨l + 1, by omega⟩, by simp [c]⟩
  have hspan : ⊤ ≤ Submodule.span F (Set.range c) := by
    refine (top_v _ fun l j hl hj => ?_).ge
    by_cases hmem : (⟨⟨l, hl⟩, ⟨j, hj⟩⟩ : Idx r k) ∈ Set.range ψ
    · obtain ⟨i, hi⟩ := hmem
      revert hi
      refine Fin.cases ?_ (fun i => ?_) i
      · intro hi
        simp only [ψ, Fin.cases_zero] at hi
        obtain rfl : 0 = l := congrArg (fun p : Idx r k => (p.1 : ℕ)) hi
        obtain rfl : k 0 - 1 = j := congrArg (fun p : Idx r k => (p.2 : ℕ)) hi
        exact Submodule.subset_span ⟨.inl 0, by simp [c]⟩
      · intro hi
        simp only [ψ, Fin.cases_succ] at hi
        obtain rfl : 0 = j := congrArg (fun p : Idx r k => (p.2 : ℕ)) hi
        exact hx l hl
    · have h1 := Submodule.subset_span (R := F) (Set.mem_range_self (f := c)
        (.inr (z.symm ⟨_, hmem⟩)))
      simp only [c, Sum.elim_inr, Equiv.apply_symm_apply] at h1
      have h2 : (if j + 1 = k l then v F (l - 1) 0 else 0 : W F r k) ∈
          Submodule.span F (Set.range c) := by
        split_ifs
        · exact hx _ (by omega)
        · exact zero_mem _
      have h3 := add_mem h1 h2
      simp only [q, sub_add_cancel] at h3
      exact h3
  have hfin : Fintype.card (Fin (r + 1) ⊕ σ) = finrank F (W F r k) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]; omega
  let B := basisOfTopLeSpanOfCardEqFinrank c hspan hfin
  have hB : ∀ i, B i = c i := fun i => by simp [B]
  refine ⟨B, ?_⟩
  have : opA F r k = Matrix.toLin B B (JZ F r σ) := by
    refine B.ext fun i => ?_
    rw [Matrix.toLin_self, Fintype.sum_sum_type]
    rcases i with i | x
    · simp only [JZ, zero_smul, Finset.sum_const_zero, add_zero, hB]
      have h1 : ∑ a : Fin (r + 1), (if a.val = i.val + 1 then (1 : F) else 0) • c (.inl a) =
          v F i.val 0 := by
        by_cases hi : i.val < r
        · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
          · simp [c]
          · intro a _ ha
            have : a.val ≠ i.val + 1 := fun h => ha (Fin.ext h)
            simp [this]
          · simp
        · rw [v_of_le (by omega)]
          refine Finset.sum_eq_zero fun a _ => ?_
          have : a.val ≠ i.val + 1 := by omega
          simp [this]
      rw [h1]
      by_cases hi : i.val = 0
      · have h2 : ¬ (k 0 - 1 = 0) := by omega
        have h3 : k 0 - 1 + 1 = k 0 := by omega
        simp only [c, Sum.elim_inl, hi, ite_true]
        rw [opA, L_v _ (by omega) (by omega), ite_eq_right h2, ite_eq_left h3]
      · have h3 : i.val - 1 + 1 = i.val := by omega
        simp only [c, Sum.elim_inl, hi, ite_false]
        rw [opA, L_v _ (by omega) (hk _ (by omega)), ite_eq_left rfl, h3]
    · simp only [JZ, zero_smul, Finset.sum_const_zero, add_zero, hB]
      rcases hz : z x with ⟨⟨⟨l, hl⟩, ⟨j, hj⟩⟩, hp⟩
      simp only at hj
      have hj0 : j ≠ 0 := by
        rintro rfl; exact hp ⟨Fin.succ ⟨l, hl⟩, by simp [ψ]⟩
      have hcx : c (.inr x) = q ⟨⟨l, hl⟩, ⟨j, hj⟩⟩ := by
        simp only [c, Sum.elim_inr]; rw [hz]
      rw [hcx]; simp only [q]
      rw [map_sub, opA, L_v _ hl hj, ite_eq_right hj0]
      split_ifs with h
      · have hl0 : l ≠ 0 := by
          rintro rfl
          refine hp ⟨0, ?_⟩
          obtain rfl : j = k 0 - 1 := by omega
          simp [ψ]
        have h3 : l - 1 + 1 = l := by omega
        rw [L_v _ (by omega) (hk _ (by omega)), ite_eq_left rfl, h3, sub_self]
      · simp
  rw [this, LinearMap.toMatrix_toLin]

/-- A torsion `T` in the model decomposes the Jordan matrix. -/
theorem decomposes_of_model {σ : Type*} [Fintype σ] [DecidableEq σ] {K s : ℕ} (hr : 1 ≤ r)
    (h0 : 2 ≤ k 0) (hk : ∀ l, l < r → 1 ≤ k l) (hσ : Fintype.card σ + (r + 1) = ∑ l : Fin r, k l)
    (hK : ∀ l, l < r → k l ≤ K) (hy : ∀ l, y l ∈ Lev F r k 1) (hs : 0 < s)
    (hT : opT y ^ s = 1) : Decomposes K (JZ F r σ) := by
  obtain ⟨c, hc⟩ := exists_basis (F := F) hr h0 hk hσ
  refine ⟨LinearMap.toMatrix c c (opT y), LinearMap.toMatrix c c (opN y), ?_, ⟨s, hs, ?_⟩, ?_⟩
  · rw [← map_add, ← hc, opT, sub_add_cancel]
  · rw [LinearMap.toMatrix_pow, hT, LinearMap.toMatrix_one]
  · rw [LinearMap.toMatrix_pow, N_pow hK hy, map_zero]
end model
end TORNIL
