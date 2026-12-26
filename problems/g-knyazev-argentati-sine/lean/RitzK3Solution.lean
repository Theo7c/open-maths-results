/-
PARTIAL RESULT, k = 3 ONLY. One-file version of the RitzK3 library, generated from its modules.
The registry entry g-knyazev-argentati-sine asks for every k; this file does not settle it.
Final theorem: `OMA.S_g_knyazev_argentati_sine.K3.registryK3_proved`.
-/
import Mathlib

section -- RitzK3.Statement

/-
PARTIAL (k = 3 only). Compiles, no `sorry`. Theorem: `registryK3_proved` in `Final.lean`.

The public registry statement `main` asks for every k; this development proves k = 3 only and
does not solve `main`. The namespace and the four definitions are copied verbatim from the
registry file, so do not import both. Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace OMA.S_g_knyazev_argentati_sine

open Matrix

/-! ## 1. Registry definitions, copied verbatim -/

/-- The eigenvalues of a Hermitian matrix in decreasing order, with multiplicity. -/
noncomputable def eigs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) : List ℝ :=
  ((Finset.univ.val.map hB.eigenvalues).sort (· ≤ ·)).reverse

/-- The sines of the principal angles between the ranges of `X` and `Y`, in decreasing order. -/
noncomputable def sines {d k : ℕ} (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) : List ℝ :=
  ((Finset.univ.val.map hM.eigenvalues).sort (· ≤ ·)).map fun μ => Real.sqrt (1 - μ)

/-- The sum of the `m` largest entries of a list of reals. -/
noncomputable def topSum (l : List ℝ) (m : ℕ) : ℝ :=
  (((l : Multiset ℝ).sort (· ≤ ·)).reverse.take m).sum

/-- The spectral spread `sⱼ = λⱼ(A) - λ_{d-j+1}(A)` for `1 ≤ j ≤ d/2`, `0` otherwise. -/
noncomputable def spread {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ) : ℝ :=
  if 1 ≤ j ∧ 2 * j ≤ d then (eigs A hA).getD (j - 1) 0 - (eigs A hA).getD (d - j) 0 else 0

/-! ## 2. The registry statement and its k = 3 specialisation -/

/-- The proposition of the registry's `main`, for all `k`. NOT claimed anywhere here. -/
def RegistryStatement : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k,
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

/-- The same proposition with `k = 3`: the PARTIAL target. All `d` (also `d < 3`, where the
hypotheses cannot hold) and all `m ≤ 3` (also `m = 0`) are included. -/
def RegistryK3 : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin 3) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ 3,
      topSum ((List.finRange 3).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

/-- Sanity check: the target is an instance of the registry statement. The converse
is not available: `RegistryK3` does not give `RegistryStatement`. -/
theorem registryK3_of_registry (h : RegistryStatement) : RegistryK3 :=
  fun d A X Y hA hX hY hM hXX hYY m hm => h d 3 A X Y hA hX hY hM hXX hYY m hm

namespace K3

open scoped ComplexOrder

/-! ## 3. From the paper form to the registry form

The paper bounds the sum of `|Delta_i|` over EVERY set `I` of `m` indices. The registry sorts the
list and adds the first `m` entries. `topSum_map_finRange_le` passes from the first to the second.
-/

/-- Paper form of (KA) for fixed `k` and `m`: every `m`-element index set is bounded. The steps
need `k = 1, 2` too (decoupling), so `k` stays a parameter; nothing is claimed for `k ≥ 4`. -/
def SubsetBound (k m : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 →
    ∀ I : Finset (Fin k), I.card = m →
      ∑ i ∈ I, |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0| ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

/-- The paper theorem (1.1), k = 3. -/
def PaperK3 : Prop := ∀ m ≤ 3, SubsetBound 3 m

/-- If every `m`-subset sum is at most `B`, so is the sum of the `m` largest. -/
theorem topSum_map_finRange_le {k : ℕ} (f : Fin k → ℝ) (m : ℕ) (hm : m ≤ k) (B : ℝ)
    (h : ∀ I : Finset (Fin k), I.card = m → ∑ i ∈ I, f i ≤ B) :
    topSum ((List.finRange k).map f) m ≤ B := by
  obtain ⟨S, hS⟩ : ∃ S : List ℝ,
      S = ((((List.finRange k).map f : List ℝ) : Multiset ℝ).sort (· ≤ ·)).reverse := ⟨_, rfl⟩
  have hperm : S.Perm ((List.finRange k).map f) := by
    rw [hS]
    exact (List.reverse_perm _).trans (Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _))
  have hlen : (S.take m).length = m := by
    rw [List.length_take, hperm.length_eq, List.length_map, List.length_finRange]
    exact min_eq_left hm
  obtain ⟨l', hp, hs⟩ := List.exists_perm_sublist (List.take_sublist m S) hperm
  obtain ⟨l'', hs'', hl'⟩ := List.sublist_map_iff.1 hs
  have hnd : l''.Nodup := List.Nodup.sublist hs'' (List.nodup_finRange k)
  have hsum : (S.take m).sum = ∑ i ∈ l''.toFinset, f i := by
    rw [List.sum_toFinset f hnd, ← hl']
    exact hp.sum_eq.symm
  have hcard : l''.toFinset.card = m := by
    have h1 : l'.length = l''.length := by rw [hl', List.length_map]
    rw [List.toFinset_card_of_nodup hnd, ← h1, hp.length_eq, hlen]
  have hgoal : topSum ((List.finRange k).map f) m = (S.take m).sum := by
    rw [hS]; rfl
  rw [hgoal, hsum]
  exact h _ hcard

/-- The paper theorem gives the registry form for k = 3. -/
theorem registryK3_of_paperK3 (h : PaperK3) : RegistryK3 := by
  intro d A X Y hA hX hY hM hXX hYY m hm
  exact topSum_map_finRange_le _ m hm _ (h m hm d A X Y hA hX hY hM hXX hYY)

/-- `m = 0` is trivial, so the paper theorem is `m = 1, 2` (step 5) and `m = 3`. -/
theorem paperK3_of_levels (h1 : SubsetBound 3 1) (h2 : SubsetBound 3 2) (h3 : SubsetBound 3 3) :
    PaperK3 := by
  intro m hm
  interval_cases m
  · intro d A X Y hA hX hY hM _ _ I hI
    rw [Finset.card_eq_zero.1 hI]
    simp
  · exact h1
  · exact h2
  · exact h3

/-! ## 4. The m = 3 bound: dimension 6, extremiser, 3 x 3 core -/

/-- `F`, the total change in Ritz values. -/
noncomputable def total {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin 3) ℂ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) : ℝ :=
  ∑ i : Fin 3, |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|

/-- `R = s₁σ₁ + s₂σ₂ + s₃σ₃`. -/
noncomputable def bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin 3) ℂ)
    (hA : A.IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) : ℝ :=
  ∑ j ∈ Finset.range 3, spread A hA (j + 1) * (sines X Y hM).getD j 0

/-- `F ≤ L R` for all data in dimension `d`. -/
def TotalBound (d : ℕ) (L : ℝ) : Prop :=
  ∀ (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin 3) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 →
    total A X Y hX hY ≤ L * bound A X Y hA hM

/-- Output of step 8 (3.4) with 3.5: a worst case in `d = 6`, `s₃ = 0`, in principal bases. -/
structure Extremiser where
  A : Matrix (Fin 6) (Fin 6) ℂ
  X : Matrix (Fin 6) (Fin 3) ℂ
  Y : Matrix (Fin 6) (Fin 3) ℂ
  c : Fin 3 → ℝ
  L : ℝ
  hA : A.IsHermitian
  hX : (Xᴴ * A * X).IsHermitian
  hY : (Yᴴ * A * Y).IsHermitian
  hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian
  hXX : Xᴴ * X = 1
  hYY : Yᴴ * Y = 1
  /-- principal bases: `X* Y = C` -/
  principal : Xᴴ * Y = Matrix.diagonal fun i => (c i : ℂ)
  c_nonneg : ∀ i, 0 ≤ c i
  c_mono : Monotone c
  c_le_one : ∀ i, c i ≤ 1
  one_lt_L : 1 < L
  spread_three : spread A hA 3 = 0
  bound_pos : 0 < bound A X Y hA hM
  attained : total A X Y hX hY = L * bound A X Y hA hM
  maximal : TotalBound 6 L

/-- Output of steps 9, 11 and 12: everything that steps 13 to 16b use. Only 3 x 3 matrices.

Indices are 0-based, so `c 0 < c 1 < c 2` and `g 0 > g 1 > g 2 = 0`. `h`, `kap` are the Ritz values
(decreasing, with multiplicity), `e` the signs. `M_trace` says: on each eigenspace of `H` the trace
of `M` is the sum of the signs there. With `M_contraction` this is the paper's cluster form
`I - 2 rr`; on a cluster with one sign it forces `M = ± I`. Same for `N`. -/
structure CoreData where
  c : Fin 3 → ℝ
  g : Fin 3 → ℝ
  h : Fin 3 → ℝ
  kap : Fin 3 → ℝ
  e : Fin 3 → ℝ
  H : Matrix (Fin 3) (Fin 3) ℂ
  K : Matrix (Fin 3) (Fin 3) ℂ
  T : Matrix (Fin 3) (Fin 3) ℂ
  M : Matrix (Fin 3) (Fin 3) ℂ
  N : Matrix (Fin 3) (Fin 3) ℂ
  U : Matrix (Fin 3) (Fin 3) ℂ
  V : Matrix (Fin 3) (Fin 3) ℂ
  c_zero : 0 ≤ c 0
  c_01 : c 0 < c 1
  c_12 : c 1 < c 2
  c_two : c 2 ≤ 1
  g_01 : g 1 < g 0
  g_1 : 0 < g 1
  g_2 : g 2 = 0
  U_unitary : Uᴴ * U = 1
  V_unitary : Vᴴ * V = 1
  h_antitone : Antitone h
  kap_antitone : Antitone kap
  H_eq : H = U * Matrix.diagonal (fun i => (h i : ℂ)) * Uᴴ
  K_eq : K = V * Matrix.diagonal (fun i => (kap i : ℂ)) * Vᴴ
  /-- step 9: no Ritz change vanishes -/
  delta_ne : ∀ i, h i ≠ kap i
  e_eq : ∀ i, e i = if kap i < h i then 1 else -1
  /-- step 9: the signs are mixed -/
  mixed : ∃ i j, e i = 1 ∧ e j = -1
  M_herm : M.IsHermitian
  N_herm : N.IsHermitian
  M_contraction : (1 - M * M).PosSemidef
  N_contraction : (1 - N * N).PosSemidef
  M_comm : M * H = H * M
  N_comm : N * K = K * N
  M_trace : ∀ t : ℝ,
    (M * (U * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Uᴴ)).trace =
      ∑ i, if h i = t then (e i : ℂ) else 0
  N_trace : ∀ t : ℝ,
    (N * (V * Matrix.diagonal (fun i => if kap i = t then (1 : ℂ) else 0) * Vᴴ)).trace =
      ∑ i, if kap i = t then (e i : ℂ) else 0
  /-- (E), first equation: `T M = C (H M - G)` -/
  eqX : T * M = Matrix.diagonal (fun i => (c i : ℂ)) *
    (H * M - Matrix.diagonal fun i => (g i : ℂ))
  /-- (E), second equation: `N T = (N K + G) C` -/
  eqY : N * T = (N * K + Matrix.diagonal fun i => (g i : ℂ)) *
    Matrix.diagonal fun i => (c i : ℂ)
  /-- value equation: `tr (H M) - tr (K N) = 2 (g₁ + g₂)` -/
  value : (H * M).trace - (K * N).trace = ((2 * (g 0 + g 1) : ℝ) : ℂ)
  /-- step 12: no principal plane decouples -/
  no_decoupling : ¬ ∃ i, ∀ j, j ≠ i → H i j = 0 ∧ K i j = 0 ∧ T i j = 0 ∧ T j i = 0

/-- LINK 1 (3.4, dimension reduction). Proved in a later file. -/
def ReductionToSix : Prop := TotalBound 6 1 → ∀ d, TotalBound d 1

/-- LINK 2 (3.4 existence, 3.5 determinant step, principal bases). Proved in a later file. -/
def ExtremiserExists : Prop := ¬ TotalBound 6 1 → Nonempty Extremiser

/-- LINK 3 (3.6, 3.7, 3.8). Proved in a later file. -/
def MultipliersExist : Prop := Nonempty Extremiser → Nonempty CoreData

/-- LINK 4 (steps 13 to 16b): finite 3 x 3 algebra. Proved in `CoreBothC.lean`. -/
def CoreImpossible : Prop := CoreData → False

/-- Links 1 to 4 give the total bound. -/
theorem totalBound_of_links (l1 : ReductionToSix) (l2 : ExtremiserExists)
    (l3 : MultipliersExist) (l4 : CoreImpossible) : ∀ d, TotalBound d 1 := by
  refine l1 ?_
  by_contra hno
  obtain ⟨D⟩ := l3 (l2 hno)
  exact l4 D

/-- The total bound is the `m = 3` case. -/
theorem subsetBound_three_of_total (h : ∀ d, TotalBound d 1) : SubsetBound 3 3 := by
  intro d A X Y hA hX hY hM hXX hYY I hI
  have hIu : I = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hI, Fintype.card_fin]
  subst hIu
  have := h d A X Y hA hX hY hM hXX hYY
  rw [one_mul] at this
  exact this

/-- The k = 3 registry statement follows from the four links and
step 5. All six hypotheses are proved in later files. PARTIAL: `k = 3` only. -/
theorem registryK3_of_links
    (step5_one : SubsetBound 3 1) (step5_two : SubsetBound 3 2)
    (l1 : ReductionToSix) (l2 : ExtremiserExists)
    (l3 : MultipliersExist) (l4 : CoreImpossible) : RegistryK3 :=
  registryK3_of_paperK3 <| paperK3_of_levels step5_one step5_two <|
    subsetBound_three_of_total (totalBound_of_links l1 l2 l3 l4)

end K3

end OMA.S_g_knyazev_argentati_sine

end -- RitzK3.Statement

section -- RitzK3.Foundations

/-
PARTIAL (k = 3 only). Compiles, no `sorry`. Finite and linear-algebra tools for the k = 3 proof.
Lemma A, Lemma T, Weyl and compression are proved in `Spectral.lean`; step 13 in `Core.lean`.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Registry to paper: the lists -/

/-- PROOF DRAFTED. The registry list is the list of Mathlib's ordered eigenvalues. -/
theorem eigs_eq_ofFn {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    eigs B hB = List.ofFn hB.eigenvalues₀ := by
  unfold eigs
  apply List.Perm.eq_of_sortedGE
  · rw [List.sortedGE_reverse]
    exact List.sortedLE_iff_pairwise.2 (Multiset.pairwise_sort _ _)
  · exact hB.eigenvalues₀_antitone.sortedGE_ofFn
  · refine (List.reverse_perm _).trans (Multiset.coe_eq_coe.1 ?_)
    rw [Multiset.sort_eq, ← Fin.univ_val_map]
    have h : hB.eigenvalues =
        hB.eigenvalues₀ ∘ (Fintype.equivOfCardEq (Fintype.card_fin _)).symm := rfl
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- PROOF DRAFTED. -/
theorem eigs_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    (eigs B hB).length = n := by
  rw [eigs_eq_ofFn, List.length_ofFn, Fintype.card_fin]

/-- PROOF DRAFTED. `getD` never reaches its default value on the indices the statement uses. -/
theorem eigs_getD {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) (i : ℕ)
    (hi : i < n) :
    (eigs B hB).getD i 0 = hB.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact hi⟩ := by
  have hl : i < (eigs B hB).length := by rw [eigs_length]; exact hi
  rw [List.getD_eq_getElem _ _ hl]
  simp only [eigs_eq_ofFn, List.getElem_ofFn]

/-- PROOF DRAFTED. An isometry `Fin 3 → Fin d` needs `3 ≤ d`; so `d < 3` is vacuous. -/
theorem three_le_of_isometry {d : ℕ} (X : Matrix (Fin d) (Fin 3) ℂ) (hX : Xᴴ * X = 1) :
    3 ≤ d := by
  have h := Matrix.rank_conjTranspose_mul_self X
  rw [hX, Matrix.rank_one, Fintype.card_fin] at h
  exact h.le.trans (Matrix.rank_le_height X)

/-- PROOF DRAFTED. The registry spread vanishes beyond `d / 2`, as in the paper. -/
theorem spread_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ)
    (h : ¬ 2 * j ≤ d) : spread A hA j = 0 := by
  unfold spread
  exact if_neg fun hh => h hh.2

/-! ## 2. Lemma A for k = 3 (Wielandt-type transport)

ROUTE CHANGE. The paper proves Lemma A for every `k` with generic flags and a limit in the
Grassmannian. For `k = 3` a dimension count is enough. In the 3-dimensional target write
`F₁ ⊆ F₂` for the images of the spans of the first one or two Ritz vectors, and `G₂ ⊇ G₃` for the
spans of the Ritz vectors `2..3` and `3..3`. The subspace `W` needed for each index set is:

* `{i}`: a nonzero vector of `Fᵢ ∩ Gᵢ` (`exists_common_vector`);
* `{1,2}`: `F₂`;   `{2,3}`: `G₂`;   `{1,2,3}`: everything;
* `{1,3}`: a plane containing `F₁` and `G₃` (`transport_one_three`).
-/

section Transport

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- PROOF DRAFTED. -/
theorem exists_common_vector (F G : Submodule ℂ V)
    (h : Module.finrank ℂ V < Module.finrank ℂ F + Module.finrank ℂ G) :
    ∃ w : V, w ∈ F ∧ w ∈ G ∧ w ≠ 0 := by
  have hne : F ⊓ G ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.2 hbot)
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, (Submodule.mem_inf.1 hw).1, (Submodule.mem_inf.1 hw).2, hw0⟩

/-- PROOF DRAFTED. The only index set that needs a construction. -/
theorem transport_one_three (F₁ F₂ G₃ : Submodule ℂ V) (h12 : F₁ ≤ F₂)
    (hF₁ : Module.finrank ℂ F₁ = 1) (hF₂ : Module.finrank ℂ F₂ = 2)
    (hG₃ : Module.finrank ℂ G₃ = 1) :
    ∃ W : Submodule ℂ V, Module.finrank ℂ W = 2 ∧ F₁ ≤ W ∧ G₃ ≤ W := by
  by_cases hle : G₃ ≤ F₂
  · exact ⟨F₂, hF₂, h12, hle⟩
  · refine ⟨F₁ ⊔ G₃, ?_, le_sup_left, le_sup_right⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq F₁ G₃
    have h2 : Module.finrank ℂ (F₁ ⊓ G₃ : Submodule ℂ V) = 0 := by
      by_contra hne
      have h3 : F₁ ⊓ G₃ = G₃ :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact hle (le_trans (le_of_eq h3.symm) (inf_le_left.trans h12))
    omega

end Transport

/-- PROOF DRAFTED. A vector in the span of the first `i + 1` eigenvectors has Rayleigh quotient
at least `lam i`; `w j` is the squared modulus of coordinate `j`. -/
theorem rayleigh_lower {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) (hs : ∀ j, i < j → w j = 0) :
    lam i * ∑ j, w j ≤ ∑ j, lam j * w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact mul_le_mul_of_nonneg_right (hlam hj) (hw j)
  · rw [hs j hj]; simp

/-- PROOF DRAFTED. The mirror bound on the span of the eigenvectors `i, i + 1, ...`. -/
theorem rayleigh_upper {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) (hs : ∀ j, j < i → w j = 0) :
    ∑ j, lam j * w j ≤ lam i * ∑ j, w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt i j with hj | hj
  · exact mul_le_mul_of_nonneg_right (hlam hj) (hw j)
  · rw [hs j hj]; simp

/-! ## 3. Lemma T (trace criterion) -/

/-- PROOF DRAFTED. Summation by parts as an inequality. -/
theorem abel_lower (a x : ℕ → ℝ) (n : ℕ) :
    (∀ i, i < n → a (i + 1) ≤ a i) →
    (∀ p, p ≤ n + 1 → 0 ≤ ∑ i ∈ Finset.range p, x i) →
    a n * ∑ i ∈ Finset.range (n + 1), x i ≤ ∑ i ∈ Finset.range (n + 1), a i * x i := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro ha hS
    have h1 := ih (fun i hi => ha i (by omega)) (fun p hp => hS p (by omega))
    have h2 := ha n (by omega)
    have h3 := hS (n + 1) (by omega)
    rw [Finset.sum_range_succ (fun i => a i * x i) (n + 1), Finset.sum_range_succ x (n + 1)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h3]

/-- PROOF DRAFTED. If the partial sums of `x` are at most those of `v`, with equal totals, and
`a` decreases, then `∑ a x ≤ ∑ a v` (T2). -/
theorem abel_majorisation (a x v : ℕ → ℝ) (n : ℕ) (ha : ∀ i, i < n → a (i + 1) ≤ a i)
    (hp : ∀ p, p ≤ n + 1 → ∑ i ∈ Finset.range p, x i ≤ ∑ i ∈ Finset.range p, v i)
    (ht : ∑ i ∈ Finset.range (n + 1), x i = ∑ i ∈ Finset.range (n + 1), v i) :
    ∑ i ∈ Finset.range (n + 1), a i * x i ≤ ∑ i ∈ Finset.range (n + 1), a i * v i := by
  have h := abel_lower a (fun i => v i - x i) n ha (fun p hp' => by
    rw [Finset.sum_sub_distrib]; exact sub_nonneg.2 (hp p hp'))
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [ht] at h
  linarith

/-- PROOF DRAFTED. Weights in `[0,1]` with the same total as the indicator of `top` cannot beat
`top`, if a level `t` separates `top` from the rest. This is the Ky Fan step, and with the row sums
of a doubly stochastic matrix it replaces Birkhoff's theorem in (T1). -/
theorem weighted_le_top {ι : Type*} [Fintype ι] (top : ι → Prop) [DecidablePred top]
    (x w : ι → ℝ) (t : ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)
    (hsum : ∑ j, w j = ∑ j, if top j then (1 : ℝ) else 0)
    (htop : ∀ j, top j → t ≤ x j) (hrest : ∀ j, ¬ top j → x j ≤ t) :
    ∑ j, w j * x j ≤ ∑ j, (if top j then (1 : ℝ) else 0) * x j := by
  have key : 0 ≤ ∑ j, ((if top j then (1 : ℝ) else 0) - w j) * (x j - t) := by
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : top j
    · rw [if_pos hj]
      exact mul_nonneg (sub_nonneg.2 (h1 j)) (sub_nonneg.2 (htop j hj))
    · rw [if_neg hj]
      nlinarith [mul_nonneg (h0 j) (sub_nonneg.2 (hrest j hj))]
  have expand : ∑ j, ((if top j then (1 : ℝ) else 0) - w j) * (x j - t) =
      ∑ j, (if top j then (1 : ℝ) else 0) * x j - ∑ j, w j * x j
        - t * (∑ j, (if top j then (1 : ℝ) else 0) - ∑ j, w j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [expand, hsum] at key
  linarith

/-! ## 4. Lemmas B and C and the counting rule

ROUTE CHANGE. The paper uses Sylvester's law and Haynsworth additivity. Only the inequality
"number of eigenvalues above `sig` is at most `pos(q) - m`" is needed, and an explicit positive
subspace gives it by dimension count. No inertia theory is used.
-/

/-- PROOF DRAFTED. **Lemma B** as an identity: the form vanishes on
`a₊ = a, b₊ = -κa, b₋ = b, a₋ = -κb`. `A₀`, `B₀` are the real parts of the Hermitian forms. -/
theorem lemmaB_null {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A₀ B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hA : ∀ x y, A₀ x y = A₀ y x) (hB : ∀ x y, B₀ x y = B₀ y x)
    (sig c kappa : ℝ) (hsig : 0 ≤ sig) (hc : c ^ 2 = 1 - sig ^ 2)
    (hk : kappa * (1 + sig) = c) (a b : V) :
    A₀ (a - kappa • b) (a - kappa • b) + B₀ (b - kappa • a) (b - kappa • a)
      + c * (A₀ (a - kappa • b) (b - kappa • a) + B₀ (a - kappa • b) (b - kappa • a))
      - sig * (A₀ a a - B₀ (kappa • a) (kappa • a) - A₀ (kappa • b) (kappa • b) + B₀ b b) = 0 := by
  have hne : (1 + sig) ≠ 0 := by positivity
  have h1 : kappa * c = 1 - sig := by
    apply mul_right_cancel₀ hne
    linear_combination c * hk + hc
  have h2 : kappa ^ 2 * (1 + sig) = 1 - sig := by linear_combination kappa * hk + h1
  have h3 : c * (1 + kappa ^ 2) = 2 * kappa := by linear_combination kappa * h1 - hk
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hA b a, hB b a]
  linear_combination (-(A₀ a a) - B₀ b b) * h1 + (A₀ b b + B₀ a a) * (h2 - h1)
    + (A₀ a b + B₀ a b) * h3

section Counting

variable {𝕜 E V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The form `q_sig` of Lemma C, `q(u) = |W u|² - sig ⟨Γ u, u⟩`. -/
noncomputable def qForm (W : E →ₗ[𝕜] V) (Γ : E →ₗ[𝕜] E) (sig : ℝ) (u : E) : ℝ :=
  ‖W u‖ ^ 2 - sig * RCLike.re (inner 𝕜 (Γ u) u)

/-- PROOF DRAFTED. **Lemma C**, algebraic core, with `D = W Γ W*`. For `Γ v = -v`,
`q(Γ W* z + v) = |(D - sig) z + W v|² + sig ⟨(D - sig) z, z⟩ + sig |v|²`. -/
theorem lemmaC_identity (W : E →ₗ[𝕜] V) (Ws : V →ₗ[𝕜] E) (Γ : E →ₗ[𝕜] E)
    (hadj : ∀ u z, inner 𝕜 (W u) z = inner 𝕜 u (Ws z))
    (hΓs : ∀ u w, inner 𝕜 (Γ u) w = inner 𝕜 u (Γ w)) (hΓ2 : ∀ u, Γ (Γ u) = u)
    (sig : ℝ) (z : V) (v : E) (hv : Γ v = -v) :
    qForm W Γ sig (Γ (Ws z) + v) =
      ‖(W (Γ (Ws z)) - (sig : 𝕜) • z) + W v‖ ^ 2
        + sig * RCLike.re (inner 𝕜 (W (Γ (Ws z)) - (sig : 𝕜) • z) z) + sig * ‖v‖ ^ 2 := by
  have e1 : RCLike.re (inner 𝕜 (Ws z) (Γ (Ws z))) = RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) := by
    rw [hadj, hΓs]
  have e2 : RCLike.re (inner 𝕜 (Ws z) v) = RCLike.re (inner 𝕜 (W v) z) := by
    rw [hadj, inner_re_symm]
  have e3 : RCLike.re (inner 𝕜 v (Γ (Ws z))) = -RCLike.re (inner 𝕜 (W v) z) := by
    rw [← hΓs, hv, inner_neg_left, map_neg, hadj]
  have e4 : RCLike.re (inner 𝕜 (Γ (Γ (Ws z) + v)) (Γ (Ws z) + v)) =
      RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) + 2 * RCLike.re (inner 𝕜 (W v) z) - ‖v‖ ^ 2 := by
    rw [map_add, hΓ2, hv, inner_add_left, inner_add_right, inner_add_right, inner_neg_left,
      inner_neg_left]
    simp only [map_add, map_neg]
    rw [e1, e2, e3, inner_self_eq_norm_sq]
    ring
  have e5 : ‖(W (Γ (Ws z)) - (sig : 𝕜) • z) + W v‖ ^ 2 =
      ‖W (Γ (Ws z)) + W v‖ ^ 2
        - 2 * (sig * (RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) + RCLike.re (inner 𝕜 (W v) z)))
        + sig ^ 2 * ‖z‖ ^ 2 := by
    have h : (W (Γ (Ws z)) - (sig : 𝕜) • z) + W v = (W (Γ (Ws z)) + W v) - (sig : 𝕜) • z := by
      abel
    rw [h, norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, inner_add_left, map_add,
      norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have e6 : RCLike.re (inner 𝕜 (W (Γ (Ws z)) - (sig : 𝕜) • z) z) =
      RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) - sig * ‖z‖ ^ 2 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq]
  unfold qForm
  rw [e4, e5, e6, map_add]
  ring

/-- PROOF DRAFTED. A positive and a nonpositive subspace meet in `0`. -/
theorem finrank_add_le_of_pos_nonpos [FiniteDimensional 𝕜 E] (q : E → ℝ) (P N : Submodule 𝕜 E)
    (hP : ∀ x ∈ P, x ≠ 0 → 0 < q x) (hN : ∀ x ∈ N, q x ≤ 0) :
    Module.finrank 𝕜 P + Module.finrank 𝕜 N ≤ Module.finrank 𝕜 E := by
  refine Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 ?_)
  intro x hx hx'
  by_contra h0
  exact absurd (hP x hx h0) (not_lt.2 (hN x hx'))

/-- PROOF DRAFTED. **Counting rule.** `Z`: span of eigenvectors of `D = W Γ W*` with eigenvalue
above `sig`. `Em`: the `-1` space of `Γ`, of dimension `m`. `N`: a subspace on which `q ≤ 0`
(Lemma B gives dimension at least `m - e`). Then `dim Z ≤ dim E - m - dim N`, which is `e` when
`dim E = 2 m` and `dim N = m - e`. -/
theorem counting_rule [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
    (W : E →ₗ[𝕜] V) (Ws : V →ₗ[𝕜] E) (Γ : E →ₗ[𝕜] E)
    (hadj : ∀ u z, inner 𝕜 (W u) z = inner 𝕜 u (Ws z))
    (hΓs : ∀ u w, inner 𝕜 (Γ u) w = inner 𝕜 u (Γ w)) (hΓ2 : ∀ u, Γ (Γ u) = u)
    (sig : ℝ) (hsig : 0 < sig) (Z : Submodule 𝕜 V) (Em N : Submodule 𝕜 E)
    (hZ : ∀ z ∈ Z, z ≠ 0 → 0 < RCLike.re (inner 𝕜 (W (Γ (Ws z)) - (sig : 𝕜) • z) z))
    (hEm : ∀ v ∈ Em, Γ v = -v) (hN : ∀ u ∈ N, qForm W Γ sig u ≤ 0) :
    Module.finrank 𝕜 Z + Module.finrank 𝕜 Em + Module.finrank 𝕜 N ≤ Module.finrank 𝕜 E := by
  let φ : (Z × Em) →ₗ[𝕜] E := (Γ ∘ₗ Ws ∘ₗ Z.subtype).coprod Em.subtype
  have hφ : ∀ p : Z × Em, φ p = Γ (Ws (p.1 : V)) + (p.2 : E) := fun _ => rfl
  have hpos : ∀ p : Z × Em, p ≠ 0 → 0 < qForm W Γ sig (φ p) := by
    rintro ⟨z, v⟩ hne
    rw [hφ, lemmaC_identity W Ws Γ hadj hΓs hΓ2 sig (z : V) (v : E) (hEm v v.2)]
    have hsq := sq_nonneg ‖(W (Γ (Ws (z : V))) - (sig : 𝕜) • (z : V)) + W (v : E)‖
    by_cases hz : (z : V) = 0
    · have hv : (v : E) ≠ 0 := by
        intro hv
        exact hne (Prod.ext (Subtype.ext hz) (Subtype.ext hv))
      have h1 : 0 < ‖(v : E)‖ := norm_pos_iff.2 hv
      have h2 : RCLike.re (inner 𝕜 (W (Γ (Ws (z : V))) - (sig : 𝕜) • (z : V)) (z : V)) = 0 := by
        rw [hz, inner_zero_right, map_zero]
      rw [h2]
      have h3 : 0 < sig * ‖(v : E)‖ ^ 2 := by positivity
      linarith
    · have h1 := mul_pos hsig (hZ z z.2 hz)
      have h2 : 0 ≤ sig * ‖(v : E)‖ ^ 2 := by positivity
      linarith
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    have h1 := hpos p hne
    rw [hp] at h1
    simp [qForm] at h1
  have hrange : Module.finrank 𝕜 (LinearMap.range φ) =
      Module.finrank 𝕜 Z + Module.finrank 𝕜 Em := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]
  rw [← hrange]
  refine finrank_add_le_of_pos_nonpos (qForm W Γ sig) (LinearMap.range φ) N ?_ hN
  rintro x ⟨p, rfl⟩ hx
  refine hpos p fun hp => hx ?_
  rw [hp, map_zero]

end Counting

/-! ## 5. Step 7 without angles

ROUTE CHANGE. The paper gets `F ≤ (theta₁ / sin theta₁) R`. The same telescoping gives
`F ≤ (3 - 2 cos theta₁) R`, because `sin (theta_j - theta_{j+1}) = s_j c_{j+1} - c_j s_{j+1}`.
The factor still tends to 1 as `theta₁ → 0`, which is all that step 8 needs, and no `arcsin`
is involved. -/

/-- PROOF DRAFTED. The three coefficients of step 7. Here `x, y, z` are the sines and
`c₁ ≤ c₂ ≤ c₃` the cosines. -/
theorem angle_profile_factor (x y z c₁ c₂ c₃ : ℝ) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (h12 : c₁ ≤ c₂) (h23 : c₂ ≤ c₃) (h3 : c₃ ≤ 1) :
    (x * c₂ - c₁ * y) + (y * c₃ - c₂ * z) + z ≤ (3 - 2 * c₁) * x ∧
    (y * c₃ - c₂ * z) + z ≤ (3 - 2 * c₁) * y ∧
    z ≤ (3 - 2 * c₁) * z := by
  have hy : 0 ≤ y := hz.trans hyz
  have hx : 0 ≤ x := hy.trans hxy
  have h1 : 0 ≤ 1 - c₁ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hx (show 0 ≤ 1 - c₂ by linarith),
      mul_nonneg (sub_nonneg.2 hxy) h1, mul_nonneg hy (sub_nonneg.2 h3),
      mul_nonneg (show 0 ≤ x - z by linarith) h1, mul_nonneg hz (sub_nonneg.2 h12)]
  · nlinarith [mul_nonneg hy (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 hyz) h1,
      mul_nonneg hz (sub_nonneg.2 h12), mul_nonneg hy h1]
  · nlinarith [mul_nonneg hz h1]

/-! ## 6. Steps 10 and 11: multipliers without differentiable eigenvalues -/

/-- PROOF DRAFTED. **One multiplier for all directions.** If for every linear functional `f` some
point `z` of a compact convex set satisfies `f z ≤ 0`, then the set contains `0`. This is the only
separation argument steps 10 and 11 need. -/
theorem zero_mem_of_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hconv : Convex ℝ S) (hcomp : IsCompact S)
    (hdir : ∀ f : StrongDual ℝ E, ∃ z ∈ S, f z ≤ 0) : (0 : E) ∈ S := by
  by_contra h0
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed h0
  obtain ⟨z, hz, hfz⟩ := hdir f
  have h1 := hf z hz
  rw [map_zero] at hu
  linarith

/-- PROOF DRAFTED. **Quadratic gap bound.** `lam j` are the eigenvalues of `H`, `l` one of them,
`gam` a gap, `w j` squared coordinates of a unit vector `u`. It says
`gam |⟨(H - l) u, u⟩| ≤ ‖(H - l) u‖²`. For an eigenvector `u` of `H + t H'` at the matching
position, Weyl's inequality makes the right side `O(t²)`, so
`lam_i (H + t H') = l + t ⟨H' u, u⟩ + O(t²)`. This replaces the perturbation theorem (T5). -/
theorem quadratic_gap {ι : Type*} [Fintype ι] (lam w : ι → ℝ) (l gam : ℝ)
    (hgam : 0 ≤ gam) (hw : ∀ j, 0 ≤ w j) (hgap : ∀ j, lam j = l ∨ gam ≤ |lam j - l|) :
    gam * |∑ j, (lam j - l) * w j| ≤ ∑ j, (lam j - l) ^ 2 * w j := by
  have h1 : |∑ j, (lam j - l) * w j| ≤ ∑ j, |lam j - l| * w j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)]
  refine (mul_le_mul_of_nonneg_left h1 hgam).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases hgap j with hj | hj
  · rw [hj]; simp
  · rw [← sq_abs (lam j - l)]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (lam j - l)) (sub_nonneg.2 hj)) (hw j)]

/-- PROOF DRAFTED. (T8) for three numbers, as step 10 uses it. Only the range `[c, a]` and the total
are needed, not a sorted majorisation. -/
theorem prod_three_ge (a b c x y z : ℝ) (hc : 0 ≤ c) (hbc : c ≤ b) (hab : b ≤ a)
    (hx : c ≤ x) (hx' : x ≤ a) (hy : c ≤ y) (hy' : y ≤ a) (hz : c ≤ z) (hz' : z ≤ a)
    (hs : x + y + z = a + b + c) : a * b * c ≤ x * y * z := by
  have hx0 : 0 ≤ x := hc.trans hx
  have ha0 : 0 ≤ a := (hc.trans hbc).trans hab
  rcases le_total b x with hbx | hxb
  · have h1 : c * (a + b - x) ≤ y * z := by
      have e : a + b - x = y + z - c := by linarith
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hz)]
    have h2 : a * b ≤ x * (a + b - x) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hbx)]
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    have h4 := mul_le_mul_of_nonneg_left h1 hx0
    nlinarith [h3, h4]
  · have h1 : a * (b + c - x) ≤ y * z := by
      have e : b + c - x = y + z - a := by linarith
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 hy') (sub_nonneg.2 hz')]
    have h2 : b * c ≤ x * (b + c - x) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hxb) (sub_nonneg.2 hx)]
    have h3 := mul_le_mul_of_nonneg_left h2 ha0
    have h4 := mul_le_mul_of_nonneg_left h1 hx0
    nlinarith [h3, h4]

/-! ## 7. The 3 x 3 core: step 13 and reusable identities -/

/-- PROOF DRAFTED. Action of `I - 2 a a*` on a vector. -/
theorem reflection_apply (a w : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, ((if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j)) * w j =
      w i - 2 * a i * ∑ j, (starRingEnd ℂ) (a j) * w j := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- PROOF DRAFTED. **Step 13, algebraic core** (prefix pattern, odd value simple on both sides).

`h3` is equation (3), `C H - C G M = K C + N G C`, entry by entry; `M = I - 2 a a*`,
`N = I - 2 b b*`; `H a = l a`, `K b = l' b`. The order facts of the prefix pattern enter only as:
`l ≠ l'`, `l` is not an eigenvalue of `K`, `l'` is not an eigenvalue of `H`. Conclusion: every
off-diagonal entry of `H`, `K`, `T` vanishes, so every principal plane decouples. The case
`c 0 = 0` is included: only the squares of the `c i` must differ.

ROUTE CHANGE. The paper tests against eigenvectors of `K`; here `C a - s b` is shown to be in the
kernel of `K - l`, so no eigenbasis is needed. -/
theorem prefix_core (c g : Fin 3 → ℝ) (H K T M N : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3 → ℂ)
    (l l' : ℝ) (hll : l ≠ l')
    (hc : ∀ i j, i ≠ j → c i ^ 2 ≠ c j ^ 2)
    (hHs : ∀ i j, (starRingEnd ℂ) (H i j) = H j i) (hKs : ∀ i j, (starRingEnd ℂ) (K i j) = K j i)
    (hMs : ∀ i j, (starRingEnd ℂ) (M i j) = M j i) (hNs : ∀ i j, (starRingEnd ℂ) (N i j) = N j i)
    (hM : ∀ i j, M i j = (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hN : ∀ i j, N i j = (if i = j then (1 : ℂ) else 0) - 2 * b i * (starRingEnd ℂ) (b j))
    (ha1 : ∑ j, (starRingEnd ℂ) (a j) * a j = 1) (hb1 : ∑ j, (starRingEnd ℂ) (b j) * b j = 1)
    (hHa : ∀ i, ∑ j, H i j * a j = (l : ℂ) * a i) (hKb : ∀ i, ∑ j, K i j * b j = (l' : ℂ) * b i)
    (h3 : ∀ i j, (c i : ℂ) * H i j - (c i : ℂ) * ((g i : ℂ) * M i j) =
      K i j * (c j : ℂ) + N i j * ((g j : ℂ) * (c j : ℂ)))
    (hT : ∀ i j, T i j = (c i : ℂ) * (H i j - (g i : ℂ) * M i j))
    (hKl : ∀ v : Fin 3 → ℂ, (∀ i, ∑ j, K i j * v j = (l : ℂ) * v i) → ∀ i, v i = 0)
    (hHl : ∀ v : Fin 3 → ℂ, (∀ i, ∑ j, H i j * v j = (l' : ℂ) * v i) → ∀ i, v i = 0) :
    ∀ i j, i ≠ j → H i j = 0 ∧ K i j = 0 ∧ T i j = 0 := by
  -- the adjoint of (3): `H C - M G C = C K + C G N`
  have h3' : ∀ i j, H i j * (c j : ℂ) - M i j * ((g j : ℂ) * (c j : ℂ)) =
      (c i : ℂ) * K i j + (c i : ℂ) * ((g i : ℂ) * N i j) := by
    intro i j
    have e := congrArg (starRingEnd ℂ) (h3 j i)
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, hHs, hKs, hMs, hNs] at e
    linear_combination e
  -- `M a = -a`, `N b = -b`
  have hMa : ∀ i, ∑ j, M i j * a j = -a i := by
    intro i
    simp only [hM]
    rw [reflection_apply, ha1]
    ring
  have hNb : ∀ i, ∑ j, N i j * b j = -b i := by
    intro i
    simp only [hN]
    rw [reflection_apply, hb1]
    ring
  obtain ⟨β, hβ⟩ : ∃ β : ℂ,
      β = ∑ j, (starRingEnd ℂ) (b j) * ((g j : ℂ) * (c j : ℂ) * a j) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℂ,
      α = ∑ j, (starRingEnd ℂ) (a j) * ((g j : ℂ) * (c j : ℂ) * b j) := ⟨_, rfl⟩
  have hNw : ∀ i, ∑ j, N i j * ((g j : ℂ) * (c j : ℂ) * a j) =
      (g i : ℂ) * (c i : ℂ) * a i - 2 * b i * β := by
    intro i
    simp only [hN]
    rw [reflection_apply b (fun j => (g j : ℂ) * (c j : ℂ) * a j) i, ← hβ]
  have hMw : ∀ i, ∑ j, M i j * ((g j : ℂ) * (c j : ℂ) * b j) =
      (g i : ℂ) * (c i : ℂ) * b i - 2 * a i * α := by
    intro i
    simp only [hM]
    rw [reflection_apply a (fun j => (g j : ℂ) * (c j : ℂ) * b j) i, ← hα]
  -- (K - l) C a = 2 β b   and   (H - l') C b = -2 α a
  have key1 : ∀ i, ∑ j, K i j * ((c j : ℂ) * a j) =
      (l : ℂ) * ((c i : ℂ) * a i) + 2 * β * b i := by
    intro i
    have e1 := hHa i
    have e2 := hMa i
    have e3 := hNw i
    simp only [Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination -(a 0 * h3 i 0 + a 1 * h3 i 1 + a 2 * h3 i 2) + (c i : ℂ) * e1
      - (c i : ℂ) * (g i : ℂ) * e2 - e3
  have key2 : ∀ i, ∑ j, H i j * ((c j : ℂ) * b j) =
      (l' : ℂ) * ((c i : ℂ) * b i) - 2 * α * a i := by
    intro i
    have e1 := hKb i
    have e2 := hNb i
    have e3 := hMw i
    simp only [Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination (b 0 * h3' i 0 + b 1 * h3' i 1 + b 2 * h3' i 2) + (c i : ℂ) * e1
      + (c i : ℂ) * (g i : ℂ) * e2 + e3
  have hne : (l' : ℂ) - (l : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hll (Complex.ofReal_injective h).symm
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s * ((l' : ℂ) - (l : ℂ)) = 2 * β :=
    ⟨2 * β / ((l' : ℂ) - (l : ℂ)), div_mul_cancel₀ _ hne⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℂ, s' * ((l' : ℂ) - (l : ℂ)) = 2 * α :=
    ⟨2 * α / ((l' : ℂ) - (l : ℂ)), div_mul_cancel₀ _ hne⟩
  -- `C a = s b` and `C b = s' a`
  have k1 : ∀ i, (c i : ℂ) * a i - s * b i = 0 := by
    refine hKl (fun j => (c j : ℂ) * a j - s * b j) ?_
    intro i
    have e1 := key1 i
    have e2 := hKb i
    simp only [Fin.sum_univ_three] at e1 e2 ⊢
    linear_combination e1 - s * e2 - b i * hs
  have k2 : ∀ i, (c i : ℂ) * b i - s' * a i = 0 := by
    refine hHl (fun j => (c j : ℂ) * b j - s' * a j) ?_
    intro i
    have e1 := key2 i
    have e2 := hHa i
    simp only [Fin.sum_univ_three] at e1 e2 ⊢
    linear_combination e1 - s' * e2 + a i * hs'
  -- `a` has a single nonzero coordinate `i₀`, and `b` vanishes elsewhere too
  have hsq : ∀ i, a i ≠ 0 → (c i : ℂ) ^ 2 = s * s' := fun i hi =>
    mul_right_cancel₀ hi (by linear_combination (c i : ℂ) * k1 i + s * k2 i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall
    push_neg at hall
    simp [hall] at ha1
  have za : ∀ j, j ≠ i₀ → a j = 0 := by
    intro j hj
    by_contra hja
    have h1 : (c j : ℂ) ^ 2 = (c i₀ : ℂ) ^ 2 := (hsq j hja).trans (hsq i₀ hi₀).symm
    exact hc j i₀ hj (by exact_mod_cast h1)
  have zb : ∀ j, j ≠ i₀ → b j = 0 := by
    intro j hj
    by_contra hjb
    have e1 := k2 j
    rw [za j hj, mul_zero, sub_zero] at e1
    have hcj : (c j : ℂ) = 0 := (mul_eq_zero.1 e1).resolve_right hjb
    have e2 := k1 j
    rw [za j hj, mul_zero, zero_sub, neg_eq_zero] at e2
    have hs0 : s = 0 := (mul_eq_zero.1 e2).resolve_right hjb
    have e3 := k1 i₀
    rw [hs0, zero_mul, sub_zero] at e3
    have hci : (c i₀ : ℂ) = 0 := (mul_eq_zero.1 e3).resolve_right hi₀
    refine hc j i₀ hj ?_
    rw [Complex.ofReal_eq_zero.1 hcj, Complex.ofReal_eq_zero.1 hci]
  have hM0 : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    rw [hM, if_neg hij]
    by_cases hi : i = i₀
    · rw [za j fun h => hij (hi.trans h.symm)]; simp
    · rw [za i hi]; simp
  have hN0 : ∀ i j, i ≠ j → N i j = 0 := by
    intro i j hij
    rw [hN, if_neg hij]
    by_cases hi : i = i₀
    · rw [zb j fun h => hij (hi.trans h.symm)]; simp
    · rw [zb i hi]; simp
  intro i j hij
  have e1 := h3 i j
  have e2 := h3' i j
  rw [hM0 i j hij, hN0 i j hij] at e1 e2
  have hd : (c i : ℂ) ^ 2 - (c j : ℂ) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hc i j hij (by exact_mod_cast h)
  have hH0 : H i j = 0 := by
    refine (mul_eq_zero.1 (?_ : ((c i : ℂ) ^ 2 - (c j : ℂ) ^ 2) * H i j = 0)).resolve_left hd
    linear_combination (c i : ℂ) * e1 - (c j : ℂ) * e2
  have hK0 : K i j = 0 := by
    refine (mul_eq_zero.1 (?_ : ((c i : ℂ) ^ 2 - (c j : ℂ) ^ 2) * K i j = 0)).resolve_left hd
    linear_combination (c j : ℂ) * e1 - (c i : ℂ) * e2
  refine ⟨hH0, hK0, ?_⟩
  rw [hT, hH0, hM0 i j hij]
  ring

/-- PROOF DRAFTED. The pair inequality that closes step 14; `t = cos (phi_i - phi_j)`. -/
theorem step14_pair (x y e f t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ht : t ≤ 1) :
    (x - y) ^ 2 * (e ^ 2 + f ^ 2) ≤ (x ^ 2 + y ^ 2) * (e ^ 2 + f ^ 2) - 4 * x * y * e * f * t := by
  have h1 : 0 ≤ x * y * (e - f) ^ 2 := mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)
  have h2 : 0 ≤ x * y * (e * f) * (1 - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg hx hy) (mul_nonneg he hf)) (sub_nonneg.2 ht)
  nlinarith [h1, h2]

/-- PROOF DRAFTED. Step 15A: the identity behind the sign of `q z₁ z₂ W₀`. `C₁, C₂` are the
squared cosines, `f_i = g_i C_i`. -/
theorem step15_identity (g₁ g₂ C₁ C₂ : ℝ) :
    g₂ * (g₂ * C₂) - g₁ * (g₁ * C₁) - (g₁ + g₂) * (g₂ * C₂ - g₁ * C₁) =
      -(g₁ * g₂ * (C₂ - C₁)) := by
  ring

/-- PROOF DRAFTED. Step 16a, case 1: the identity that gives the last contradiction. -/
theorem step16a_identity (g₁ g₂ C₁ C₂ : ℝ) :
    (g₁ + g₂) * (C₁ * g₁ - C₂ * g₂) - (C₁ * g₁ ^ 2 - C₂ * g₂ ^ 2) = g₁ * g₂ * (C₁ - C₂) := by
  ring

/-- PROOF DRAFTED. Signature lemma of step 16b: a path Laplacian is a sum of two squares.
`star p * p` is the squared modulus. -/
theorem step16b_laplacian (r s : ℝ) (p₀ p₁ p₂ : ℂ) :
    star p₀ * (-(r : ℂ)) * p₀ + star p₀ * r * p₁ + star p₁ * r * p₀
      + star p₁ * (-(r : ℂ) - s) * p₁ + star p₁ * s * p₂ + star p₂ * s * p₁
      + star p₂ * (-(s : ℂ)) * p₂ =
    -(r : ℂ) * (star (p₀ - p₁) * (p₀ - p₁)) - (s : ℂ) * (star (p₁ - p₂) * (p₁ - p₂)) := by
  simp only [star_sub]
  ring

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.Foundations

section -- RitzK3.Core

/- Uncompiled proof draft for the k = 3 algebraic core. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

private abbrev CoreMat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev coreDiag (d : Fin 3 → ℝ) : CoreMat :=
  diagonal fun i => (d i : ℂ)

private theorem core_sandwich_mul (Q A B : CoreMat) (hQ : Q * Qᴴ = 1) :
    (Qᴴ * A * Q) * (Qᴴ * B * Q) = Qᴴ * (A * B) * Q := by
  calc
    _ = Qᴴ * A * (Q * Qᴴ) * B * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, mul_one, Matrix.mul_assoc Qᴴ A B]

private theorem core_hermitian_entry {A : CoreMat} (hA : A.IsHermitian) (i j : Fin 3) :
    (starRingEnd ℂ) (A i j) = A j i :=
  congrArg (fun B : CoreMat => B j i) hA.eq

private theorem core_row_energy (B : CoreMat) (hB : B.IsHermitian)
    (hB0 : (1 - B * B).PosSemidef) (i : Fin 3) :
    (∑ j, Complex.normSq (B i j)) ≤ 1 := by
  have hd := (Complex.le_def.mp (hB0.diag_nonneg (i := i))).1
  have he : (B * B) i i = (∑ j, (Complex.normSq (B i j) : ℂ)) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← core_hermitian_entry hB i j]
    exact Complex.mul_conj (B i j)
  have he' : (B * B) i i = ((∑ j, Complex.normSq (B i j) : ℝ) : ℂ) := by
    push_cast
    exact he
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, he', Complex.zero_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re] at hd
  exact sub_nonneg.mp hd

private theorem core_untied_multiplier (Q A : CoreMat) (d e : Fin 3 → ℝ)
    (hQ : Qᴴ * Q = 1) (hA : A.IsHermitian) (hA0 : (1 - A * A).PosSemidef)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (htie : ∀ i j, d i = d j → e i = e j)
    (htrace : ∀ t : ℝ,
      (A * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
        ∑ i, if d i = t then (e i : ℂ) else 0) :
    A = Q * coreDiag e * Qᴴ := by
  let B := Qᴴ * A * Q
  have hQQ : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hB : B.IsHermitian := by
    change (Qᴴ * A * Q)ᴴ = Qᴴ * A * Q
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have hB0 : (1 - B * B).PosSemidef := by
    have hs := hA0.conjTranspose_mul_mul_same Q
    rw [mul_sub, sub_mul, mul_one, hQ, ← core_sandwich_mul Q A A hQQ] at hs
    exact hs
  have hreal (i : Fin 3) : (↑(B i i).re : ℂ) = B i i :=
    Complex.conj_eq_iff_re.mp (core_hermitian_entry hB i i)
  have hnorm (i : Fin 3) : Complex.normSq (B i i) = (B i i).re ^ 2 := by
    conv_lhs => rw [← hreal i]
    simp [Complex.normSq_apply, pow_two]
  have hbounds (i : Fin 3) : -1 ≤ (B i i).re ∧ (B i i).re ≤ 1 := by
    have hs : Complex.normSq (B i i) ≤ ∑ j, Complex.normSq (B i j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (B i j)) (Finset.mem_univ i)
    have hsq := hs.trans (core_row_energy B hB hB0 i)
    rw [hnorm] at hsq
    constructor <;> nlinarith only [hsq, sq_nonneg ((B i i).re + 1), sq_nonneg ((B i i).re - 1)]
  have hsum (t : ℝ) :
      (∑ j, if d j = t then (B j j).re else 0) = ∑ j, if d j = t then e j else 0 := by
    let P : CoreMat := diagonal fun j => if d j = t then 1 else 0
    have ht : (B * P).trace = ∑ j, if d j = t then (e j : ℂ) else 0 := calc
      _ = (Qᴴ * (A * (Q * P))).trace := by simp only [B, Matrix.mul_assoc]
      _ = (A * (Q * P * Qᴴ)).trace := by
        rw [Matrix.trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = _ := htrace t
    have ht' := congrArg Complex.re ht
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, P, Complex.re_sum] at ht'
    convert ht' using 1 <;>
      exact Finset.sum_congr rfl (fun j _ => by by_cases hj : d j = t <;> simp [hj])
  have hdiag (i : Fin 3) : (B i i).re = e i := by
    have ht := hsum (d i)
    have zero_of_nonneg (f : Fin 3 → ℝ) (hf : ∀ j ∈ Finset.univ, 0 ≤ f j)
        (hs : ∑ j, f j = 0) : f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hs i (Finset.mem_univ i)
    rcases he i with hi | hi
    · let f : Fin 3 → ℝ := fun j => if d j = d i then e j - (B j j).re else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then e j else 0) -
            (if d j = d i then (B j j).re else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).2
        · simp [f, hj]) hs
      exact (sub_eq_zero.mp (by simpa [f] using hz)).symm
    · let f : Fin 3 → ℝ := fun j => if d j = d i then (B j j).re - e j else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then (B j j).re else 0) -
            (if d j = d i then e j else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).1
        · simp [f, hj]) hs
      exact sub_eq_zero.mp (by simpa [f] using hz)
  have hBD : B = coreDiag e := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [coreDiag, hdiag i] using (hreal i).symm
    · have hself : Complex.normSq (B i i) = 1 := by
        rw [hnorm, hdiag]
        rcases he i with h | h <;> rw [h] <;> norm_num
      have hs : (∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k)) + 1 ≤ 1 := calc
        _ = ∑ k, Complex.normSq (B i k) := by
          rw [← Finset.sum_erase_add Finset.univ (fun k => Complex.normSq (B i k))
            (Finset.mem_univ i), hself]
        _ ≤ 1 := core_row_energy B hB hB0 i
      have hj : Complex.normSq (B i j) ≤ ∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k) :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (B i k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have hz : Complex.normSq (B i j) = 0 :=
        le_antisymm (by linarith only [hj, hs]) (Complex.normSq_nonneg _)
      simpa [coreDiag, hij] using Complex.normSq_eq_zero.mp hz
  calc
    A = Q * B * Qᴴ := calc
      A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, one_mul, mul_one]
      _ = Q * B * Qᴴ := by simp only [B, Matrix.mul_assoc]
    _ = _ := by rw [hBD]

private theorem core_sign_cases (D : CoreData) (i : Fin 3) : D.e i = 1 ∨ D.e i = -1 := by
  rw [D.e_eq i]
  split <;> simp

private theorem core_sign_pos (D : CoreData) (i : Fin 3) (hi : D.e i = 1) :
    D.kap i < D.h i := by
  by_contra hn
  rw [D.e_eq i, if_neg hn] at hi
  norm_num at hi

private theorem core_sign_neg (D : CoreData) (i : Fin 3) (hi : D.e i = -1) :
    D.h i < D.kap i := by
  have hn : ¬ D.kap i < D.h i := by
    intro h
    rw [D.e_eq i, if_pos h] at hi
    norm_num at hi
  exact lt_of_le_of_ne (le_of_not_gt hn) (D.delta_ne i)

/-- The ordered Ritz spectra have no shared value at positions with opposite signs. -/
theorem core_opposite_disjoint (D : CoreData) (i j : Fin 3) (hne : D.e i ≠ D.e j) :
    D.h i ≠ D.kap j := by
  rcases core_sign_cases D i with hi | hi <;> rcases core_sign_cases D j with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · cases le_total i j with
    | inl hij => exact ne_of_gt ((D.kap_antitone hij).trans_lt (core_sign_pos D i hi))
    | inr hji => exact ne_of_lt ((D.h_antitone hji).trans_lt (core_sign_neg D j hj))
  · cases le_total i j with
    | inl hij => exact ne_of_gt ((core_sign_pos D j hj).trans_le (D.h_antitone hij))
    | inr hji => exact ne_of_lt ((core_sign_neg D i hi).trans_le (D.kap_antitone hji))
  · exact (hne (hi.trans hj.symm)).elim

/-- Each equal-value cluster carries a single sign. -/
def CoreUntied (d e : Fin 3 → ℝ) : Prop := ∀ i j, d i = d j → e i = e j

private theorem core_basis_right (Q A L : CoreMat) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * L * Qᴴ) : A * Q = Q * L := by
  rw [hA, Matrix.mul_assoc (Q * L), hQ, mul_one]

private theorem core_basis_left (Q A L : CoreMat) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * L * Qᴴ) : Qᴴ * A = L * Qᴴ := by
  rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, one_mul]

private theorem core_basis_hermitian (Q : CoreMat) (d : Fin 3 → ℝ) :
    (Q * coreDiag d * Qᴴ).IsHermitian := by
  have hd : (coreDiag d)ᴴ = coreDiag d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  change (Q * coreDiag d * Qᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

private theorem core_diag_comm (a b : Fin 3 → ℝ) :
    coreDiag a * coreDiag b = coreDiag b * coreDiag a := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    simp [coreDiag, mul_comm]
  · simp [coreDiag, h]

/-- Theorem U, step 1, in the two Ritz bases. -/
theorem core_untied_intertwining (D : CoreData)
    (hh : CoreUntied D.h D.e) (hk : CoreUntied D.kap D.e) :
    D.N * coreDiag D.c = coreDiag D.c * D.M := by
  let C := coreDiag D.c
  let G := coreDiag D.g
  let E := coreDiag D.e
  let L := coreDiag D.h
  let P := coreDiag D.kap
  let W := D.Vᴴ * C * D.U
  let Z := D.Vᴴ * (C * G) * D.U
  have hM : D.M = D.U * E * D.Uᴴ :=
    core_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
      (core_sign_cases D) hh D.M_trace
  have hN : D.N = D.V * E * D.Vᴴ :=
    core_untied_multiplier D.V D.N D.kap D.e D.V_unitary D.N_herm D.N_contraction
      (core_sign_cases D) hk D.N_trace
  have hHU : D.H * D.U = D.U * L := core_basis_right _ _ _ D.U_unitary D.H_eq
  have hMU : D.M * D.U = D.U * E := core_basis_right _ _ _ D.U_unitary hM
  have hVN : D.Vᴴ * D.N = E * D.Vᴴ := core_basis_left _ _ _ D.V_unitary hN
  have hVK : D.Vᴴ * D.K = P * D.Vᴴ := core_basis_left _ _ _ D.V_unitary D.K_eq
  have hCG : G * C = C * G := core_diag_comm D.g D.c
  have hXY : D.N * C * D.H * D.M - D.N * C * G =
      D.N * D.K * C * D.M + G * C * D.M := calc
    _ = D.N * (C * (D.H * D.M - G)) := by simp only [mul_sub, Matrix.mul_assoc]
    _ = (D.N * D.T) * D.M := by rw [← D.eqX, Matrix.mul_assoc]
    _ = _ := by rw [D.eqY]; simp only [add_mul, Matrix.mul_assoc]; rfl
  have hw : E * W * L * E - E * Z = E * P * W * E + Z * E := calc
    _ = D.Vᴴ * (D.N * C * D.H * D.M - D.N * C * G) * D.U := by
      rw [mul_sub, sub_mul]
      have h1 : E * W * L * E = (D.Vᴴ * D.N) * C * (D.H * (D.M * D.U)) := calc
        _ = E * D.Vᴴ * C * (D.H * D.U) * E := by
          rw [hHU]
          simp only [W, Matrix.mul_assoc]
        _ = _ := by rw [hVN, hMU]; simp only [Matrix.mul_assoc]
      have h2 : E * Z = (D.Vᴴ * D.N) * C * G * D.U := by
        rw [hVN]
        simp only [Z, Matrix.mul_assoc]
      rw [h1, h2]
      simp only [Matrix.mul_assoc]
    _ = D.Vᴴ * (D.N * D.K * C * D.M + G * C * D.M) * D.U := by rw [hXY]
    _ = _ := by
      rw [mul_add, add_mul, hCG]
      have h1 : ((D.Vᴴ * D.N) * D.K) * C * (D.M * D.U) = E * P * W * E := by
        rw [hVN, Matrix.mul_assoc E, hVK, hMU]
        simp only [W, Matrix.mul_assoc]
      have h2 : D.Vᴴ * (C * G) * (D.M * D.U) = Z * E := by
        rw [hMU]
        simp only [Z, Matrix.mul_assoc]
      rw [← h1, ← h2]
      simp only [Matrix.mul_assoc]
  have hw' : E * W = W * E := by
    ext i j
    have heq := congrArg (fun A : CoreMat => A i j) hw
    rw [Matrix.mul_assoc E P W] at heq
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      E, L, P, coreDiag] at heq ⊢
    by_cases hij : D.e i = D.e j
    · rw [hij, mul_comm]
    · have hn : (D.h j : ℂ) - (D.kap i : ℂ) ≠ 0 := by
        exact sub_ne_zero.mpr fun h => core_opposite_disjoint D j i (Ne.symm hij)
          (Complex.ofReal_injective h)
      have hz : W i j = 0 := by
        apply (mul_eq_zero.mp (show W i j * ((D.h j : ℂ) - (D.kap i : ℂ)) = 0 from ?_)).resolve_right hn
        rcases core_sign_cases D i with hi | hi <;> rcases core_sign_cases D j with hj | hj
        · exact (hij (hi.trans hj.symm)).elim
        · simp only [hi, hj, Complex.ofReal_one, Complex.ofReal_neg] at heq
          linear_combination -heq
        · simp only [hi, hj, Complex.ofReal_one, Complex.ofReal_neg] at heq
          linear_combination -heq
        · exact (hij (hi.trans hj.symm)).elim
      simp [hz]
  have hUU : D.U * D.Uᴴ = 1 := mul_eq_one_comm.mp D.U_unitary
  have hVV : D.V * D.Vᴴ = 1 := mul_eq_one_comm.mp D.V_unitary
  change D.N * C = C * D.M
  calc
    _ = D.V * (E * W) * D.Uᴴ := by
      rw [hN]
      have h : (D.V * E * D.Vᴴ) * C * (D.U * D.Uᴴ) = D.V * (E * W) * D.Uᴴ := by
        simp only [W, Matrix.mul_assoc]
      rw [hUU, mul_one] at h
      exact h
    _ = D.V * (W * E) * D.Uᴴ := by rw [hw']
    _ = _ := by
      rw [hM]
      have h : (D.V * D.Vᴴ) * C * (D.U * E * D.Uᴴ) = D.V * (W * E) * D.Uᴴ := by
        simp only [W, Matrix.mul_assoc]
      rw [hVV, one_mul] at h
      exact h.symm


private theorem core_diag_sign_sq (D : CoreData) : coreDiag D.e * coreDiag D.e = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    rcases core_sign_cases D i with hi | hi <;> simp [Matrix.diagonal_mul, coreDiag, hi]
  · simp [Matrix.diagonal_mul, coreDiag, Matrix.one_apply, hij]

private theorem core_reflection_sq (Q A E : CoreMat) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * E * Qᴴ) (hE : E * E = 1) : A * A = 1 := calc
  _ = Q * E * (Qᴴ * Q) * E * Qᴴ := by rw [hA]; simp only [Matrix.mul_assoc]
  _ = Q * (E * E) * Qᴴ := by rw [hQ, mul_one, Matrix.mul_assoc Q E E]
  _ = _ := by rw [hE, mul_one]; exact mul_eq_one_comm.mp hQ

private theorem core_cos_sq_ne (D : CoreData) (i j : Fin 3) (hij : i ≠ j) :
    (D.c i : ℂ) ^ 2 ≠ (D.c j : ℂ) ^ 2 := by
  have hn (k : Fin 3) : 0 ≤ D.c k := by
    fin_cases k
    · exact D.c_zero
    · exact D.c_zero.trans D.c_01.le
    · exact D.c_zero.trans (D.c_01.trans D.c_12).le
  have hc : D.c i ≠ D.c j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact D.c_01.ne
      | exact D.c_01.ne'
      | exact D.c_12.ne
      | exact D.c_12.ne'
      | exact (D.c_01.trans D.c_12).ne
      | exact (D.c_01.trans D.c_12).ne'
  intro h
  have hr : D.c i ^ 2 = D.c j ^ 2 := by exact_mod_cast h
  have hp : (D.c i - D.c j) * (D.c i + D.c j) = 0 := by linear_combination hr
  rcases mul_eq_zero.mp hp with hp | hp
  · exact hc (sub_eq_zero.mp hp)
  · exact hc (by linarith only [hp, hn i, hn j])

private theorem core_comm_sq_offdiag (D : CoreData) (A : CoreMat)
    (hA : A * (coreDiag D.c * coreDiag D.c) = (coreDiag D.c * coreDiag D.c) * A)
    (i j : Fin 3) (hij : i ≠ j) : A i j = 0 := by
  have h := congrArg (fun B : CoreMat => B i j) hA
  simp only [coreDiag, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h
  have hz : A i j * ((D.c i : ℂ) ^ 2 - (D.c j : ℂ) ^ 2) = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (core_cos_sq_ne D i j hij))

/-- Theorem U, steps 1 to 3. Every principal plane decouples in the absence of opposite-sign ties. -/
theorem core_untied_decouples (D : CoreData)
    (hh : CoreUntied D.h D.e) (hk : CoreUntied D.kap D.e) :
    ∀ i j : Fin 3, i ≠ j → D.H i j = 0 ∧ D.K i j = 0 ∧ D.T i j = 0 := by
  let C := coreDiag D.c
  let G := coreDiag D.g
  have hC : Cᴴ = C := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [C, coreDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [C, coreDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  have hNC : D.N * C = C * D.M := core_untied_intertwining D hh hk
  have hCN : C * D.N = D.M * C := by
    have h := congrArg Matrix.conjTranspose hNC
    simpa only [Matrix.conjTranspose_mul, hC, D.N_herm.eq, D.M_herm.eq] using h
  have hMS : D.M * (C * C) = (C * C) * D.M := calc
    _ = (D.M * C) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C * (D.N * C) := by rw [← hCN, Matrix.mul_assoc]
    _ = _ := by rw [hNC, Matrix.mul_assoc]
  have hNS : D.N * (C * C) = (C * C) * D.N := calc
    _ = (D.N * C) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C * (D.M * C) := by rw [hNC, Matrix.mul_assoc]
    _ = _ := by rw [← hCN, Matrix.mul_assoc]
  have hMM : D.M * D.M = 1 :=
    core_reflection_sq _ _ _ D.U_unitary
      (core_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
        (core_sign_cases D) hh D.M_trace) (core_diag_sign_sq D)
  have hNN : D.N * D.N = 1 :=
    core_reflection_sq _ _ _ D.V_unitary
      (core_untied_multiplier D.V D.N D.kap D.e D.V_unitary D.N_herm D.N_contraction
        (core_sign_cases D) hk D.N_trace) (core_diag_sign_sq D)
  have hTX : D.T = C * (D.H - G * D.M) := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have hTY : D.T = (D.K + D.N * G) * C := calc
    _ = D.N * (D.N * D.T) := by rw [← Matrix.mul_assoc, hNN, one_mul]
    _ = _ := by
      rw [D.eqY]
      change D.N * ((D.N * D.K + G) * C) = _
      rw [← Matrix.mul_assoc, mul_add, ← Matrix.mul_assoc D.N D.N, hNN, one_mul]
  have hentry (i j : Fin 3) (hij : i ≠ j) :
      D.T i j = (D.c i : ℂ) * D.H i j ∧ D.T i j = D.K i j * (D.c j : ℂ) := by
    have hm := core_comm_sq_offdiag D D.M hMS i j hij
    have hn := core_comm_sq_offdiag D D.N hNS i j hij
    constructor
    · have hx := congrArg (fun B : CoreMat => B i j) hTX
      simpa only [C, G, coreDiag, Matrix.diagonal_mul, Matrix.sub_apply, hm, mul_zero,
        sub_zero] using hx
    · have hy := congrArg (fun B : CoreMat => B i j) hTY
      simpa only [C, G, coreDiag, Matrix.mul_diagonal, Matrix.add_apply, hn, zero_mul,
        add_zero] using hy
  have hH : D.H.IsHermitian := by rw [D.H_eq]; exact core_basis_hermitian D.U D.h
  have hK : D.K.IsHermitian := by rw [D.K_eq]; exact core_basis_hermitian D.V D.kap
  intro i j hij
  obtain ⟨hx, hy⟩ := hentry i j hij
  obtain ⟨hx', hy'⟩ := hentry j i hij.symm
  have h1 := hx.symm.trans hy
  have h2 := congrArg (starRingEnd ℂ) (hx'.symm.trans hy')
  simp only [map_mul, Complex.conj_ofReal, core_hermitian_entry hH,
    core_hermitian_entry hK] at h2
  have hzero : ((D.c i : ℂ) ^ 2 - (D.c j : ℂ) ^ 2) * D.H i j = 0 := by
    linear_combination (D.c i : ℂ) * h1 - (D.c j : ℂ) * h2
  have hHij := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (core_cos_sq_ne D i j hij))
  have kzero : ((D.c i : ℂ) ^ 2 - (D.c j : ℂ) ^ 2) * D.K i j = 0 := by
    linear_combination (D.c j : ℂ) * h1 - (D.c i : ℂ) * h2
  have hKij := (mul_eq_zero.mp kzero).resolve_left (sub_ne_zero.mpr (core_cos_sq_ne D i j hij))
  exact ⟨hHij, hKij, by rw [hx, hHij, mul_zero]⟩

theorem core_untied_impossible (D : CoreData)
    (hh : CoreUntied D.h D.e) (hk : CoreUntied D.kap D.e) : False := by
  apply D.no_decoupling
  refine ⟨0, fun j hj => ?_⟩
  obtain ⟨h, k, t⟩ := core_untied_decouples D hh hk 0 j hj.symm
  exact ⟨h, k, t, (core_untied_decouples D hh hk j 0 hj).2.2⟩

private theorem core_prefix_untied (d e : Fin 3 → ℝ) (hd : Antitone d)
    (h0 : e 0 = 1) (h1 : e 1 = 1) (h2 : e 2 = -1) (hs : d 2 < d 1) :
    CoreUntied d e := by
  have hs0 : d 2 < d 0 := hs.trans_le (hd (show (0 : Fin 3) ≤ 1 by decide))
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact h0.trans h1.symm
    | exact h1.trans h0.symm
    | exact (hs.ne h).elim
    | exact (hs.ne h.symm).elim
    | exact (hs0.ne h).elim
    | exact (hs0.ne h.symm).elim

/-- Step 13, via the stronger untied theorem. -/
theorem core_prefix_simple_proved (D : CoreData) (h0 : D.e 0 = 1) (h1 : D.e 1 = 1)
    (h2 : D.e 2 = -1) (hsimple : D.kap 2 < D.kap 1) : False := by
  have hs : D.h 2 < D.h 1 :=
    ((core_sign_neg D 2 h2).trans hsimple).trans (core_sign_pos D 1 h1)
  exact core_untied_impossible D (core_prefix_untied D.h D.e D.h_antitone h0 h1 h2 hs)
    (core_prefix_untied D.kap D.e D.kap_antitone h0 h1 h2 hsimple)

/-- Step 15, quantified over both choices of the tied Ritz spectrum and all mixed sign patterns. -/
def CoreExactlyOneTied : Prop := ∀ D : CoreData,
  ((CoreUntied D.h D.e ∧ ¬ CoreUntied D.kap D.e) ∨
    (¬ CoreUntied D.h D.e ∧ CoreUntied D.kap D.e)) → False

/-- Step 16a. Each spectrum has a tie between positions with opposite signs. -/
def CoreBothTied : Prop := ∀ D : CoreData,
  ¬ CoreUntied D.h D.e → ¬ CoreUntied D.kap D.e → False

theorem core_impossible_of_tied (one : CoreExactlyOneTied) (both : CoreBothTied) :
    CoreImpossible := by
  intro D
  by_cases hh : CoreUntied D.h D.e <;> by_cases hk : CoreUntied D.kap D.e
  · exact core_untied_impossible D hh hk
  · exact one D (Or.inl ⟨hh, hk⟩)
  · exact one D (Or.inr ⟨hh, hk⟩)
  · exact both D hh hk


/-- Step 15B, (Sym) in the triple-tie normalization K = 0. -/
theorem core_15B_symmetry (D : CoreData) (a : Fin 3 → ℂ) (hK : D.K = 0)
    (hMM : D.M * D.M = 1)
    (ha : ∀ i j, i ≠ j → D.M i j = -2 * a i * (starRingEnd ℂ) (a j))
    (i j : Fin 3) (hij : i ≠ j) :
    let f := fun k => (D.g k : ℂ) * (D.c k : ℂ) ^ 2
    D.H i j * (f j - f i) +
      2 * a i * (starRingEnd ℂ) (a j) * ((D.g j : ℂ) * f j - (D.g i : ℂ) * f i) = 0 := by
  let C := coreDiag D.c
  let G := coreDiag D.g
  let f : Fin 3 → ℂ := fun k => (D.g k : ℂ) * (D.c k : ℂ) ^ 2
  let F : CoreMat := diagonal f
  let B := D.H - G * D.M
  have diag_adj (x : Fin 3 → ℝ) : (coreDiag x)ᴴ = coreDiag x := by
    ext k l
    by_cases h : k = l
    · subst l
      simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  have hC : Cᴴ = C := diag_adj D.c
  have hG : Gᴴ = G := diag_adj D.g
  have hF : C * (G * C) = F := by
    ext k l
    by_cases h : k = l
    · subst l
      simp only [C, G, F, f, coreDiag, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
      ring
    · simp [C, G, F, coreDiag, Matrix.diagonal_mul, h]
  have hF' : Fᴴ = F := by
    rw [← hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC, hG, Matrix.mul_assoc]
  have hH : D.H.IsHermitian := by rw [D.H_eq]; exact core_basis_hermitian D.U D.h
  have hB : Bᴴ = D.H - D.M * G := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, D.M_herm.eq, hG]
  have hTX : D.T = C * B := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have hTY : D.N * D.T = G * C := by
    rw [D.eqY, hK, mul_zero, zero_add]
  have ht : D.Tᴴ * D.N * D.T = Bᴴ * F := by
    rw [Matrix.mul_assoc, hTY, hTX, Matrix.conjTranspose_mul, hC, Matrix.mul_assoc, hF]
  have hS : (D.Tᴴ * D.N * D.T)ᴴ = D.Tᴴ * D.N * D.T := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      D.N_herm.eq, Matrix.mul_assoc]
  have hSym : Bᴴ * F = F * B := calc
    _ = D.Tᴴ * D.N * D.T := ht.symm
    _ = (D.Tᴴ * D.N * D.T)ᴴ := hS.symm
    _ = (Bᴴ * F)ᴴ := congrArg Matrix.conjTranspose ht
    _ = _ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF']
  rw [hB] at hSym
  have h := congrArg (fun A : CoreMat => A i j) hSym
  simp only [B, F, C, G, coreDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
    ha i j hij] at h
  change D.H i j * (f j - f i) +
    2 * a i * (starRingEnd ℂ) (a j) * ((D.g j : ℂ) * f j - (D.g i : ℂ) * f i) = 0
  linear_combination h

/-- Step 15B, the equal weighted-cosine case of (Sym) cannot occur when both entries of
the reflection vector are nonzero. Here the subscripts are zero-based. -/
theorem core_15B_weights_ne (g₀ g₁ c₀ c₁ : ℝ) (x y : ℂ)
    (hg : g₁ < g₀) (hg₁ : 0 < g₁) (hc₀ : 0 < c₀) (hx : x ≠ 0)
    (hsym : y * (↑(g₁ * c₁ ^ 2 - g₀ * c₀ ^ 2) : ℂ) +
      2 * x * (↑(g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2)) : ℂ) = 0) :
    g₁ * c₁ ^ 2 ≠ g₀ * c₀ ^ 2 := by
  intro he
  have hp : g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2) ≠ 0 := by
    rw [he, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hg.ne) (ne_of_gt (mul_pos (hg₁.trans hg) (pow_pos hc₀ 2)))
  have hc : (↑(g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2)) : ℂ) ≠ 0 := by
    exact_mod_cast hp
  have hd : (↑(g₁ * c₁ ^ 2 - g₀ * c₀ ^ 2) : ℂ) = 0 := by simp [he]
  have hs : 2 * x * (↑(g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2)) : ℂ) = 0 := by
    simpa only [hd, mul_zero, zero_add] using hsym
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hx) hc) hs

/-- Step 15B, the scalar contradiction when the last diagonal entry of H vanishes.
Here u represents the sum of the first two squared coordinates of the reflection vector. -/
theorem core_15B_zero_last (g₀ g₁ C₀ C₁ rho u : ℝ)
    (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hC : C₁ ≠ C₀) (hu : u ≠ 0)
    (htrace : rho * u + (1 - u) * (g₀ + g₁) = g₀ + g₁)
    (hrho : rho * (g₁ * C₁ - g₀ * C₀) = g₁ * (g₁ * C₁) - g₀ * (g₀ * C₀)) :
    False := by
  have hz : (rho - (g₀ + g₁)) * u = 0 := by linear_combination htrace
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hu)
  rw [hr] at hrho
  have hp : g₀ * g₁ * (C₁ - C₀) = 0 := by linear_combination hrho
  exact (mul_ne_zero (mul_ne_zero hg₀ hg₁) (sub_ne_zero.mpr hC)) hp

/-- Step 15B with a nonzero last diagonal entry of H. The four equations are the entries
of N' C' B' = C' G'. Taking the diagonal after multiplying by the adjugate avoids an inverse. -/
theorem core_15B_det_contradiction
    (c₀ c₁ g₀ g₁ b₀₀ b₀₁ b₁₀ b₁₁ n₀₀ n₀₁ n₁₀ n₁₁ : ℂ)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0)
    (h₀₀ : n₀₀ * c₀ * b₀₀ + n₀₁ * c₁ * b₁₀ = c₀ * g₀)
    (h₀₁ : n₀₀ * c₀ * b₀₁ + n₀₁ * c₁ * b₁₁ = 0)
    (h₁₀ : n₁₀ * c₀ * b₀₀ + n₁₁ * c₁ * b₁₀ = 0)
    (h₁₁ : n₁₀ * c₀ * b₀₁ + n₁₁ * c₁ * b₁₁ = c₁ * g₁)
    (htr : n₀₀ + n₁₁ = 1)
    (hdet : b₀₀ * b₁₁ - b₀₁ * b₁₀ = g₀ * b₁₁ + g₁ * b₀₀ - g₀ * g₁) :
    False := by
  let detB := b₀₀ * b₁₁ - b₀₁ * b₁₀
  have h0 : detB * n₀₀ = g₀ * b₁₁ := by
    apply mul_left_cancel₀ hc₀
    dsimp only [detB]
    linear_combination b₁₁ * h₀₀ - b₁₀ * h₀₁
  have h1 : detB * n₁₁ = g₁ * b₀₀ := by
    apply mul_left_cancel₀ hc₁
    dsimp only [detB]
    linear_combination b₀₀ * h₁₁ - b₀₁ * h₁₀
  change detB = _ at hdet
  have hz : g₀ * g₁ = 0 := by linear_combination -h0 - h1 + detB * htr + hdet
  exact (mul_ne_zero hg₀ hg₁) hz

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.Core

section -- RitzK3.CoreOneTied

/- Proof of step 15 of the k = 3 algebraic core. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-- Only the first two ordered Ritz values coincide. -/
def CorePair01 (d : Fin 3 → ℝ) : Prop := d 0 = d 1 ∧ d 2 < d 1

/-- Only the last two ordered Ritz values coincide. -/
def CorePair12 (d : Fin 3 → ℝ) : Prop := d 1 = d 2 ∧ d 1 < d 0

/-- All three ordered Ritz values coincide. -/
def CoreTriple (d : Fin 3 → ℝ) : Prop := ∀ i, d i = d 0

def CoreHPair01 : Prop := ∀ D : CoreData,
  CorePair01 D.h → ¬ CoreUntied D.h D.e → CoreUntied D.kap D.e → False

def CoreHPair12 : Prop := ∀ D : CoreData,
  CorePair12 D.h → ¬ CoreUntied D.h D.e → CoreUntied D.kap D.e → False

def CoreHTriple : Prop := ∀ D : CoreData,
  CoreTriple D.h → ¬ CoreUntied D.h D.e → CoreUntied D.kap D.e → False

def CoreKPair01 : Prop := ∀ D : CoreData,
  CorePair01 D.kap → ¬ CoreUntied D.kap D.e → CoreUntied D.h D.e → False

def CoreKPair12 : Prop := ∀ D : CoreData,
  CorePair12 D.kap → ¬ CoreUntied D.kap D.e → CoreUntied D.h D.e → False

def CoreKTriple : Prop := ∀ D : CoreData,
  CoreTriple D.kap → ¬ CoreUntied D.kap D.e → CoreUntied D.h D.e → False

private theorem core_oneTie_shape (d e : Fin 3 → ℝ) (hd : Antitone d)
    (ht : ¬ CoreUntied d e) : CorePair01 d ∨ CorePair12 d ∨ CoreTriple d := by
  have h01 : d 1 ≤ d 0 := hd (by decide : (0 : Fin 3) ≤ 1)
  have h12 : d 2 ≤ d 1 := hd (by decide : (1 : Fin 3) ≤ 2)
  rcases h01.eq_or_lt with h01 | h01 <;> rcases h12.eq_or_lt with h12 | h12
  · refine Or.inr (Or.inr ?_)
    intro i
    fin_cases i
    · rfl
    · exact h01
    · exact h12.trans h01
  · exact Or.inl ⟨h01.symm, h12⟩
  · exact Or.inr (Or.inl ⟨h12.symm, h01⟩)
  · exfalso
    apply ht
    have h02 := h12.trans h01
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h01.ne hij).elim
      | exact (h01.ne hij.symm).elim
      | exact (h12.ne hij).elim
      | exact (h12.ne hij.symm).elim
      | exact (h02.ne hij).elim
      | exact (h02.ne hij.symm).elim

theorem core_exactlyOneTied_of_shapes
    (h01 : CoreHPair01) (h12 : CoreHPair12) (h3 : CoreHTriple)
    (k01 : CoreKPair01) (k12 : CoreKPair12) (k3 : CoreKTriple) :
    CoreExactlyOneTied := by
  intro D h
  rcases h with ⟨hu, kt⟩ | ⟨ht, ku⟩
  · rcases core_oneTie_shape D.kap D.e D.kap_antitone kt with h | h | h
    · exact k01 D h kt hu
    · exact k12 D h kt hu
    · exact k3 D h kt hu
  · rcases core_oneTie_shape D.h D.e D.h_antitone ht with h | h | h
    · exact h01 D h ht ku
    · exact h12 D h ht ku
    · exact h3 D h ht ku

private abbrev OneMat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev oneDiag (d : Fin 3 → ℝ) : OneMat := diagonal fun i => (d i : ℂ)

private theorem core_oneTie_herm_entry {A : OneMat} (hA : A.IsHermitian) (i j : Fin 3) :
    (starRingEnd ℂ) (A i j) = A j i :=
  congrArg (fun B : OneMat => B j i) hA.eq

private theorem core_oneTie_H_herm (D : CoreData) : D.H.IsHermitian := by
  rw [D.H_eq]
  have hd : (oneDiag D.h)ᴴ = oneDiag D.h := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [oneDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [oneDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  change (D.U * oneDiag D.h * D.Uᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

private theorem core_oneTie_reflection_trace (H M : OneMat) (a : Fin 3 → ℂ) (r : ℝ)
    (ha : (∑ i, (starRingEnd ℂ) (a i) * a i) = 1)
    (hM : ∀ i j, M i j = (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hHa : ∀ i, ∑ j, H i j * a j = -(r : ℂ) * a i) :
    (H * M).trace = H.trace + 2 * (r : ℂ) := by
  have hd (i : Fin 3) :
      (H * M) i i = H i i + 2 * (r : ℂ) * ((starRingEnd ℂ) (a i) * a i) := by
    rw [Matrix.mul_apply]
    calc
      _ = (∑ j, H i j * (if j = i then (1 : ℂ) else 0)) -
          (∑ j, H i j * a j) * (2 * (starRingEnd ℂ) (a i)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hM]; ring
      _ = _ := by
        have hdelta : (∑ j : Fin 3, H i j * (if j = i then (1 : ℂ) else 0)) = H i i := by
          simp [mul_ite]
        rw [hdelta, hHa i]
        ring
  simp only [Matrix.trace, Matrix.diag_apply, hd, Finset.sum_add_distrib, ← Finset.mul_sum,
    ha, mul_one]

private theorem core_oneTie_triple_trace (D : CoreData) (hK : CoreTriple D.kap) :
    D.N.trace = ∑ i, (D.e i : ℂ) := by
  have h := D.N_trace (D.kap 0)
  have hI : diagonal (fun i => if D.kap i = D.kap 0 then (1 : ℂ) else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hK i]
    · simp [Matrix.one_apply, hij]
  have hK' (i : Fin 3) : (if D.kap i = D.kap 0 then (D.e i : ℂ) else 0) = (D.e i : ℂ) :=
    if_pos (hK i)
  simpa only [hI, hK', mul_one, D.V_unitary, mul_eq_one_comm.mp D.V_unitary] using h

/-- Step 15B in the shifted normalization. The reflection vector and the trace of the
other multiplier are the normalization data from the paper. -/
theorem core_oneTie_15B_normalized (D : CoreData) (a : Fin 3 → ℂ) (r : ℝ)
    (hK : D.K = 0) (hc0 : 0 < D.c 0) (ha0 : ∀ i, a i ≠ 0)
    (ha : (∑ k, (starRingEnd ℂ) (a k) * a k) = 1)
    (hM : ∀ i j, D.M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hMM : D.M * D.M = 1)
    (hHa : ∀ i, ∑ j, D.H i j * a j = -(r : ℂ) * a i)
    (hNtr : D.N.trace = 1) : False := by
  let C := oneDiag D.c
  let G := oneDiag D.g
  let B := D.H - G * D.M
  let A : Fin 3 → ℝ := fun i => Complex.normSq (a i)
  let F : Fin 3 → ℝ := fun i => D.g i * D.c i ^ 2
  let S := D.g 0 + D.g 1
  let u := A 0 + A 1
  have hAn (i : Fin 3) : a i * (starRingEnd ℂ) (a i) = (A i : ℂ) :=
    Complex.mul_conj (a i)
  have hAu : (u : ℂ) + (A 2 : ℂ) = 1 := by
    have hs (i : Fin 3) : (starRingEnd ℂ) (a i) * a i = (A i : ℂ) :=
      (mul_comm _ _).trans (hAn i)
    simpa only [u, Complex.ofReal_add, Fin.sum_univ_three, hs] using ha
  have hu : u ≠ 0 := by
    intro h0
    have hp : A 0 = 0 := by
      have h₀ := Complex.normSq_nonneg (a 0)
      have h₁ := Complex.normSq_nonneg (a 1)
      change A 0 + A 1 = 0 at h0
      change 0 ≤ A 0 at h₀
      change 0 ≤ A 1 at h₁
      linarith only [h0, h₀, h₁]
    exact ha0 0 (Complex.normSq_eq_zero.mp hp)
  have hg0 : 0 < D.g 0 := D.g_1.trans D.g_01
  have hc1 := hc0.trans D.c_01
  have hc2 := hc1.trans D.c_12
  have hg0c : (D.g 0 : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hg1c : (D.g 1 : ℂ) ≠ 0 := by exact_mod_cast D.g_1.ne'
  have hc0c : (D.c 0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hc1c : (D.c 1 : ℂ) ≠ 0 := by exact_mod_cast hc1.ne'
  have hc2c : (D.c 2 : ℂ) ≠ 0 := by exact_mod_cast hc2.ne'
  have hF2 : F 2 = 0 := by simp [F, D.g_2]
  have hf (i j : Fin 3) (hij : i ≠ j) :
      D.H i j * (↑(F j - F i) : ℂ) +
        2 * a i * (starRingEnd ℂ) (a j) * (↑(D.g j * F j - D.g i * F i) : ℂ) = 0 := by
    have hs := core_15B_symmetry D a hK hMM
      (fun k l hkl => by rw [hM, if_neg hkl]; ring) i j hij
    simpa only [F, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] using hs
  have hd : F 1 - F 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    have hh := hf 0 1 (by decide)
    have hs : a 0 * (starRingEnd ℂ) (a 1) ≠ 0 :=
      mul_ne_zero (ha0 0) ((map_ne_zero (starRingEnd ℂ)).mpr (ha0 1))
    apply core_15B_weights_ne (D.g 0) (D.g 1) (D.c 0) (D.c 1) _ (D.H 0 1)
      D.g_01 D.g_1 hc0 hs
    dsimp only [F] at hh
    linear_combination hh
  let rho : ℝ := (D.g 1 * F 1 - D.g 0 * F 0) / (F 1 - F 0)
  have hrho : rho * (F 1 - F 0) = D.g 1 * F 1 - D.g 0 * F 0 :=
    div_mul_cancel₀ _ hd
  have h01 : D.H 0 1 = -2 * a 0 * (starRingEnd ℂ) (a 1) * (rho : ℂ) := by
    have hdc : (↑(F 1 - F 0) : ℂ) ≠ 0 := by exact_mod_cast hd
    have hrc : (rho : ℂ) * (↑(F 1 - F 0) : ℂ) =
        (↑(D.g 1 * F 1 - D.g 0 * F 0) : ℂ) := by exact_mod_cast hrho
    apply mul_right_cancel₀ hdc
    linear_combination hf 0 1 (by decide) + 2 * a 0 * (starRingEnd ℂ) (a 1) * hrc
  have hi2 (i : Fin 3) (hi : i ≠ 2) (hg : 0 < D.g i) (hc : 0 < D.c i) :
      D.H i 2 = -2 * a i * (starRingEnd ℂ) (a 2) * (D.g i : ℂ) := by
    have hpos : 0 < F i := mul_pos hg (pow_pos hc 2)
    have hne : (F i : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hs := hf i 2 hi
    simp only [hF2, D.g_2, zero_mul, zero_sub, Complex.ofReal_neg, Complex.ofReal_mul] at hs
    apply mul_right_cancel₀ hne
    linear_combination -hs
  have h02 := hi2 0 (by decide) hg0 hc0
  have h12 := hi2 1 (by decide) D.g_1 hc1
  have Hherm := core_oneTie_H_herm D
  have h10 : D.H 1 0 = -2 * a 1 * (starRingEnd ℂ) (a 0) * (rho : ℂ) := by
    rw [← core_oneTie_herm_entry Hherm 0 1, h01]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h20 : D.H 2 0 = -2 * a 2 * (starRingEnd ℂ) (a 0) * (D.g 0 : ℂ) := by
    rw [← core_oneTie_herm_entry Hherm 0 2, h02]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h21 : D.H 2 1 = -2 * a 2 * (starRingEnd ℂ) (a 1) * (D.g 1 : ℂ) := by
    rw [← core_oneTie_herm_entry Hherm 1 2, h12]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h00 : D.H 0 0 = -(r : ℂ) + 2 * (rho : ℂ) * (A 1 : ℂ) +
      2 * (D.g 0 : ℂ) * (A 2 : ℂ) := by
    apply mul_right_cancel₀ (ha0 0)
    have hh := hHa 0
    simp only [Fin.sum_univ_three, h01, h02] at hh
    linear_combination hh + 2 * a 0 * (rho : ℂ) * hAn 1 + 2 * a 0 * (D.g 0 : ℂ) * hAn 2
  have h11 : D.H 1 1 = -(r : ℂ) + 2 * (rho : ℂ) * (A 0 : ℂ) +
      2 * (D.g 1 : ℂ) * (A 2 : ℂ) := by
    apply mul_right_cancel₀ (ha0 1)
    have hh := hHa 1
    simp only [Fin.sum_univ_three, h10, h12] at hh
    linear_combination hh + 2 * a 1 * (rho : ℂ) * hAn 0 + 2 * a 1 * (D.g 1 : ℂ) * hAn 2
  have h22 : D.H 2 2 = -(r : ℂ) + 2 * ((D.g 0 : ℂ) * (A 0 : ℂ) +
      (D.g 1 : ℂ) * (A 1 : ℂ)) := by
    apply mul_right_cancel₀ (ha0 2)
    have hh := hHa 2
    simp only [Fin.sum_univ_three, h20, h21] at hh
    linear_combination hh + 2 * a 2 * (D.g 0 : ℂ) * hAn 0 + 2 * a 2 * (D.g 1 : ℂ) * hAn 1
  have htr := D.value
  rw [hK, zero_mul, Matrix.trace_zero, sub_zero,
    core_oneTie_reflection_trace D.H D.M a r ha hM hHa] at htr
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_ofNat] at htr
  have hlast : D.H 2 2 = 2 * (u : ℂ) * ((S : ℂ) - (rho : ℂ)) := by
    simp only [u, S, Complex.ofReal_add] at hAu ⊢
    linear_combination htr - h00 - h11 - 2 * ((D.g 0 : ℂ) + (D.g 1 : ℂ)) * hAu
  by_cases hz : D.H 2 2 = 0
  · have htc : (rho : ℂ) * (u : ℂ) + (1 - (u : ℂ)) * (S : ℂ) = (S : ℂ) := by
      linear_combination (hlast - hz) / 2
    have ht : rho * u + (1 - u) * S = S := by exact_mod_cast htc
    have hcs : D.c 1 ^ 2 ≠ D.c 0 ^ 2 := by
      intro he
      have hprod : (D.c 1 - D.c 0) * (D.c 1 + D.c 0) = 0 := by linear_combination he
      exact (mul_ne_zero (sub_ne_zero.mpr D.c_01.ne') (add_pos hc1 hc0).ne') hprod
    exact core_15B_zero_last (D.g 0) (D.g 1) (D.c 0 ^ 2) (D.c 1 ^ 2) rho u
      hg0.ne' D.g_1.ne' hcs hu ht hrho
  have hr : -(r : ℂ) = 2 * (A 0 : ℂ) * ((D.g 1 : ℂ) - (rho : ℂ)) +
      2 * (A 1 : ℂ) * ((D.g 0 : ℂ) - (rho : ℂ)) := by
    simp only [S, u, Complex.ofReal_add] at hlast
    linear_combination hlast - h22
  have hB (i j : Fin 3) : B i j = D.H i j - (D.g i : ℂ) * D.M i j := by
    simp only [B, G, oneDiag, Matrix.sub_apply, Matrix.diagonal_mul]
  have b02 : B 0 2 = 0 := by rw [hB, h02, hM, if_neg (by decide : (0 : Fin 3) ≠ 2)]; ring
  have b12 : B 1 2 = 0 := by rw [hB, h12, hM, if_neg (by decide : (1 : Fin 3) ≠ 2)]; ring
  have b22 : B 2 2 = D.H 2 2 := by simp [hB, D.g_2]
  have hT : D.T = C * B := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have hNT : D.N * (C * B) = G * C := by
    rw [← hT, D.eqY, hK, mul_zero, zero_add]
  have hent (i j : Fin 3) :
      (∑ k, D.N i k * ((D.c k : ℂ) * B k j)) = (G * C) i j := by
    have hh : (D.N * (C * B)) i j = (G * C) i j := by rw [hNT]
    rw [← hh, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [C, oneDiag, Matrix.diagonal_mul]
  have hN2 (i : Fin 3) : D.N i 2 = 0 := by
    have hh := hent i 2
    rw [Matrix.mul_diagonal] at hh
    change _ = G i 2 * (D.c 2 : ℂ) at hh
    have hg : G i 2 = 0 := by
      by_cases hi : i = 2
      · subst i; simp [G, oneDiag, D.g_2]
      · simp [G, oneDiag, hi]
    simp only [hg, Fin.sum_univ_three, b02, b12, b22, mul_zero, zero_mul, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero hc2c hz)
  have htrN : D.N 0 0 + D.N 1 1 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hN2 2, add_zero] using hNtr
  have b00 : B 0 0 = (D.g 0 : ℂ) + 2 * (A 0 : ℂ) * ((D.g 1 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_pos rfl]
    simp only [u, Complex.ofReal_add] at hAu
    linear_combination h00 + hr + 2 * (D.g 0 : ℂ) * hAu + 2 * (D.g 0 : ℂ) * hAn 0
  have b11 : B 1 1 = (D.g 1 : ℂ) + 2 * (A 1 : ℂ) * ((D.g 0 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_pos rfl]
    simp only [u, Complex.ofReal_add] at hAu
    linear_combination h11 + hr + 2 * (D.g 1 : ℂ) * hAu + 2 * (D.g 1 : ℂ) * hAn 1
  have b01 : B 0 1 = 2 * a 0 * (starRingEnd ℂ) (a 1) * ((D.g 0 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_neg (by decide : (0 : Fin 3) ≠ 1), h01]
    ring
  have b10 : B 1 0 = 2 * a 1 * (starRingEnd ℂ) (a 0) * ((D.g 1 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_neg (by decide : (1 : Fin 3) ≠ 0), h10]
    ring
  have bprod : B 0 1 * B 1 0 = 4 * ((D.g 0 : ℂ) - (rho : ℂ)) *
      ((D.g 1 : ℂ) - (rho : ℂ)) * ((A 0 : ℂ) * (A 1 : ℂ)) := by
    rw [b01, b10]
    calc
      _ = 4 * ((D.g 0 : ℂ) - (rho : ℂ)) * ((D.g 1 : ℂ) - (rho : ℂ)) *
          ((a 0 * (starRingEnd ℂ) (a 0)) * (a 1 * (starRingEnd ℂ) (a 1))) := by ring
      _ = _ := by rw [hAn 0, hAn 1]
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
      (D.g 0 : ℂ) * B 1 1 + (D.g 1 : ℂ) * B 0 0 - (D.g 0 : ℂ) * (D.g 1 : ℂ) := by
    rw [b00, b11, bprod]
    ring
  have eq0 (i j : Fin 3) :
      D.N i 0 * ((D.c 0 : ℂ) * B 0 j) + D.N i 1 * ((D.c 1 : ℂ) * B 1 j) =
        (G * C) i j := by
    simpa only [Fin.sum_univ_three, hN2 i, zero_mul, add_zero] using hent i j
  have q00 := eq0 0 0
  have q01 := eq0 0 1
  have q10 := eq0 1 0
  have q11 := eq0 1 1
  simp [G, C, oneDiag, Matrix.mul_diagonal] at q00 q01 q10 q11
  apply core_15B_det_contradiction (D.c 0) (D.c 1) (D.g 0) (D.g 1)
    (B 0 0) (B 0 1) (B 1 0) (B 1 1) (D.N 0 0) (D.N 0 1) (D.N 1 0) (D.N 1 1)
    hc0c hc1c hg0c hg1c _ _ _ _ htrN hdet
  · linear_combination q00
  · linear_combination q01
  · linear_combination q10
  · linear_combination q11

private theorem core_oneTie_adjoint_eigenvector (A : OneMat) (x : Fin 3 → ℂ) (hA : A.IsHermitian)
    (hx : ∀ i, ∑ j, A i j * x j = x i) (i : Fin 3) :
    (∑ j, (starRingEnd ℂ) (x j) * A j i) = (starRingEnd ℂ) (x i) := by
  have h := congrArg (starRingEnd ℂ) (hx i)
  simp only [map_sum, map_mul, core_oneTie_herm_entry hA i] at h
  calc
    _ = ∑ j, A j i * (starRingEnd ℂ) (x j) := Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := h

/-- Step 15C with a reflection supported at just one coordinate and a normalized
rank-one tied compression. Here b is a unit vector fixed by N. -/
theorem core_oneTie_15C_single_support (D : CoreData) (a b : Fin 3 → ℂ)
    (r q : ℝ) (p : Fin 3) (hc : D.c p ≠ 0) (hqr : q + r ≠ 0)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hap : a p ≠ 0) (has : ∀ i, i ≠ p → a i = 0)
    (hb : ∑ i, (starRingEnd ℂ) (b i) * b i = 1)
    (hM : ∀ i j, D.M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hMM : D.M * D.M = 1)
    (hHa : ∀ i, ∑ j, D.H i j * a j = -(r : ℂ) * a i)
    (hK : ∀ i j, D.K i j = (q : ℂ) * b i * (starRingEnd ℂ) (b j))
    (hNb : ∀ i, ∑ j, D.N i j * b j = b i) : False := by
  let C := oneDiag D.c
  let G := oneDiag D.g
  have hone (f : Fin 3 → ℂ) : ∑ j, f j * a j = f p * a p :=
    Finset.sum_eq_single p (fun j _ hj => by rw [has j hj, mul_zero])
      (fun hp => (hp (Finset.mem_univ p)).elim)
  have hHp (i : Fin 3) : D.H i p * a p = -(r : ℂ) * a i := by
    rw [← hone]
    exact hHa i
  have hHpp : D.H p p = -(r : ℂ) := mul_right_cancel₀ hap (hHp p)
  have hHz (i : Fin 3) (hi : i ≠ p) : D.H i p = 0 := by
    have h := hHp i
    rw [has i hi, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hap
  have hHz' (i : Fin 3) (hi : i ≠ p) : D.H p i = 0 := by
    rw [← core_oneTie_herm_entry (core_oneTie_H_herm D) i p, hHz i hi, map_zero]
  have hnorm : a p * (starRingEnd ℂ) (a p) = 1 := by
    rw [mul_comm]
    exact (hone (fun i => (starRingEnd ℂ) (a i))).symm.trans ha
  have hMpp : D.M p p = -1 := by
    rw [hM, if_pos rfl]
    linear_combination -2 * hnorm
  have hMz (i : Fin 3) (hi : i ≠ p) : D.M i p = 0 := by
    simp [hM, hi, has i hi]
  have hMz' (i : Fin 3) (hi : i ≠ p) : D.M p i = 0 := by
    simp [hM, hi.symm, has i hi]
  have hT : D.T = C * (D.H - G * D.M) := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have ht (i j : Fin 3) :
      D.T i j = (D.c i : ℂ) * (D.H i j - (D.g i : ℂ) * D.M i j) := by
    have he := congrArg (fun B : OneMat => B i j) hT
    simpa only [C, G, oneDiag, Matrix.diagonal_mul, Matrix.sub_apply] using he
  have ht_diag : D.T p p = (D.c p : ℂ) * (-(r : ℂ) + (D.g p : ℂ)) := by
    rw [ht, hHpp, hMpp]
    ring
  have ht_col (i : Fin 3) (hi : i ≠ p) : D.T i p = 0 := by
    rw [ht, hHz i hi, hMz i hi]
    ring
  have mt (i : Fin 3) : (D.N * D.T) i p = D.N i p * D.T p p := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_single p (fun j _ hj => by rw [ht_col j hj, mul_zero])
      (fun hp => (hp (Finset.mem_univ p)).elim)
  have hNK : D.N * D.K = D.K := by
    ext i j
    rw [Matrix.mul_apply]
    calc
      _ = (∑ k, D.N i k * b k) * ((q : ℂ) * (starRingEnd ℂ) (b j)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hK]; ring
      _ = _ := by rw [hNb, hK]; ring
  have hNT : D.N * D.T = (D.K + G) * C := by
    rw [D.eqY, hNK]
  have hcol (i : Fin 3) :
      D.N i p * D.T p p = ((q : ℂ) * b i * (starRingEnd ℂ) (b p) + G i p) * (D.c p : ℂ) := by
    have h := congrArg (fun B : OneMat => B i p) hNT
    simpa only [mt, C, oneDiag, Matrix.mul_diagonal, Matrix.add_apply, hK] using h
  have hsum := Finset.sum_congr rfl
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      congrArg (fun z : ℂ => (starRingEnd ℂ) (b i) * z) (hcol i))
  have hG (i : Fin 3) : G i p = if i = p then (D.g p : ℂ) else 0 := by
    by_cases hi : i = p
    · subst i
      simp [G, oneDiag]
    · simp [G, oneDiag, hi]
  have hsumG : ∑ i, (starRingEnd ℂ) (b i) * G i p =
      (starRingEnd ℂ) (b p) * (D.g p : ℂ) := by
    simp [hG, mul_ite]
  have hlhs :
      (∑ i, (starRingEnd ℂ) (b i) * (D.N i p * D.T p p)) =
        (starRingEnd ℂ) (b p) * D.T p p := by
    rw [← core_oneTie_adjoint_eigenvector D.N b D.N_herm hNb p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrhs :
      (∑ i, (starRingEnd ℂ) (b i) *
        (((q : ℂ) * b i * (starRingEnd ℂ) (b p) + G i p) * (D.c p : ℂ))) =
        ((q : ℂ) + (D.g p : ℂ)) * (starRingEnd ℂ) (b p) * (D.c p : ℂ) := calc
    _ = ((∑ i, (starRingEnd ℂ) (b i) * b i) * ((q : ℂ) * (starRingEnd ℂ) (b p)) +
        ∑ i, (starRingEnd ℂ) (b i) * G i p) * (D.c p : ℂ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hb, hsumG]; ring
  rw [hlhs, hrhs, ht_diag] at hsum
  have hz : ((q : ℂ) + (r : ℂ)) * (D.c p : ℂ) * (starRingEnd ℂ) (b p) = 0 := by
    linear_combination -hsum
  have hqr' : (q : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast hqr
  have hc' : (D.c p : ℂ) ≠ 0 := by exact_mod_cast hc
  have hbzero : (starRingEnd ℂ) (b p) = 0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hqr' hc')
  have hbp : b p = 0 := (not_not.mp fun h => (map_ne_zero (starRingEnd ℂ)).mpr h hbzero)
  apply D.no_decoupling
  refine ⟨p, fun i hi => ⟨hHz' i hi, ?_, ?_, ht_col i hi⟩⟩
  · rw [hK, hbp, mul_zero, zero_mul]
  · rw [ht, hHz' i hi, hMz' i hi]
    ring

/-- Shift both Ritz spectra by t. Equal traces of the two multipliers preserve the value
equation. In step 15 the common trace comes from the mixed sign pattern. -/
noncomputable def core_oneTie_shift (D : CoreData) (t : ℝ) (htrace : D.M.trace = D.N.trace) :
    CoreData := by
  let S : OneMat := diagonal fun _ => (t : ℂ)
  let C := oneDiag D.c
  let G := oneDiag D.g
  have hcentral (A : OneMat) : A * S = S * A := by
    ext i j
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hdiag (d : Fin 3 → ℝ) : oneDiag (fun i => d i - t) = oneDiag d - S := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [oneDiag, S]
    · simp [oneDiag, S, h]
  have hS (Q : OneMat) (hQ : Qᴴ * Q = 1) : Q * S * Qᴴ = S := by
    rw [hcentral Q, Matrix.mul_assoc, mul_eq_one_comm.mp hQ, mul_one]
  have htr (A : OneMat) : (S * A).trace = (t : ℂ) * A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, S, Matrix.diagonal_mul, Finset.mul_sum]
  have hNS : D.N * (C * S) = (D.N * S) * C := by
    rw [hcentral C, Matrix.mul_assoc]
  refine {
    D with
    h := fun i => D.h i - t
    kap := fun i => D.kap i - t
    H := D.H - S
    K := D.K - S
    T := D.T - C * S
    h_antitone := fun _ _ hij => sub_le_sub_right (D.h_antitone hij) t
    kap_antitone := fun _ _ hij => sub_le_sub_right (D.kap_antitone hij) t
    H_eq := ?_
    K_eq := ?_
    delta_ne := ?_
    e_eq := ?_
    M_comm := ?_
    N_comm := ?_
    M_trace := ?_
    N_trace := ?_
    eqX := ?_
    eqY := ?_
    value := ?_
    no_decoupling := ?_ }
  · change D.H - S = D.U * oneDiag (fun i => D.h i - t) * D.Uᴴ
    rw [hdiag, mul_sub, sub_mul, hS D.U D.U_unitary, ← D.H_eq]
  · change D.K - S = D.V * oneDiag (fun i => D.kap i - t) * D.Vᴴ
    rw [hdiag, mul_sub, sub_mul, hS D.V D.V_unitary, ← D.K_eq]
  · intro i hi
    exact D.delta_ne i (by linarith only [hi])
  · intro i
    simpa only [sub_lt_sub_iff_right] using D.e_eq i
  · rw [mul_sub, sub_mul, D.M_comm, hcentral D.M]
  · rw [mul_sub, sub_mul, D.N_comm, hcentral D.N]
  · intro u
    simpa only [sub_eq_iff_eq_add] using D.M_trace (u + t)
  · intro u
    simpa only [sub_eq_iff_eq_add] using D.N_trace (u + t)
  · change (D.T - C * S) * D.M = C * ((D.H - S) * D.M - G)
    rw [sub_mul, D.eqX, Matrix.mul_assoc C S, sub_mul]
    change C * (D.H * D.M - G) - C * (S * D.M) = _
    simp only [mul_sub]
    abel
  · change D.N * (D.T - C * S) = (D.N * (D.K - S) + G) * C
    rw [mul_sub, D.eqY, hNS]
    change (D.N * D.K + G) * C - (D.N * S) * C = _
    simp only [mul_sub, add_mul, sub_mul]
    abel
  · change ((D.H - S) * D.M).trace - ((D.K - S) * D.N).trace = _
    simp only [sub_mul, Matrix.trace_sub, htr, htrace]
    linear_combination D.value
  · intro h
    apply D.no_decoupling
    obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hj => ?_⟩
    have h' := hi j hj
    change (D.H - S) i j = 0 ∧ (D.K - S) i j = 0 ∧
      (D.T - C * S) i j = 0 ∧ (D.T - C * S) j i = 0 at h'
    simpa [S, C, oneDiag, Matrix.diagonal_mul, hj, hj.symm] using h'

/-- Shifting a triple-tied K spectrum by its constant value gives the zero compression. -/
theorem core_oneTie_shift_triple_K (D : CoreData) (ht : CoreTriple D.kap)
    (htrace : D.M.trace = D.N.trace) :
    (core_oneTie_shift D (D.kap 0) htrace).K = 0 := by
  change D.K - Matrix.diagonal (fun _ => (D.kap 0 : ℂ)) = 0
  have hv : D.V * D.Vᴴ = 1 := mul_eq_one_comm.mp D.V_unitary
  let S : OneMat := diagonal fun _ => (D.kap 0 : ℂ)
  have hc : D.V * S = S * D.V := by
    ext i j
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hk : oneDiag D.kap = S :=
    congrArg Matrix.diagonal (funext fun i => by rw [ht i])
  change D.K - S = 0
  rw [D.K_eq]
  change D.V * oneDiag D.kap * D.Vᴴ - S = 0
  rw [hk, hc, Matrix.mul_assoc, hv, mul_one, sub_self]

private theorem core_oneTie_reflection_sq (M : OneMat) (a : Fin 3 → ℂ)
    (hHerm : M.IsHermitian)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j)) :
    M * M = 1 := by
  have hMa (i : Fin 3) : ∑ j, M i j * a j = -a i := by
    simp only [hM, reflection_apply, ha]
    ring
  have hcol (j : Fin 3) : ∑ k, (starRingEnd ℂ) (a k) * M k j = -(starRingEnd ℂ) (a j) := by
    have h := congrArg (starRingEnd ℂ) (hMa j)
    simp only [map_sum, map_mul, map_neg, core_oneTie_herm_entry hHerm j] at h
    calc
      _ = ∑ k, M k j * (starRingEnd ℂ) (a k) := Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := h
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = M i j - 2 * a i * ∑ k, (starRingEnd ℂ) (a k) * M k j := by
      simpa only [hM i] using reflection_apply a (fun k => M k j) i
    _ = _ := by rw [hcol j, hM, Matrix.one_apply]; ring

/-- Step 15B before the scalar shift, once the simple-side multiplier is written as a
reflection with positive majority sign. No sign condition on the shifted eigenvalue is used. -/
theorem core_oneTie_15B_of_reflection (D : CoreData) (a : Fin 3 → ℂ) (l : ℝ)
    (hK : CoreTriple D.kap) (hc0 : 0 < D.c 0) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, D.M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hHa : ∀ i, ∑ j, D.H i j * a j = (l : ℂ) * a i)
    (he : ∑ i, (D.e i : ℂ) = 1) : False := by
  have hNtr := (core_oneTie_triple_trace D hK).trans he
  have hMtr : D.M.trace = 1 := by
    have hs : ∑ i, a i * (starRingEnd ℂ) (a i) = 1 := by
      calc
        _ = ∑ i, (starRingEnd ℂ) (a i) * a i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = _ := ha
    calc
      _ = (∑ _i : Fin 3, (1 : ℂ)) - 2 * (∑ i, a i * (starRingEnd ℂ) (a i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        simp only [Matrix.trace, Matrix.diag_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [hM, if_pos rfl]; ring
      _ = _ := by rw [hs]; norm_num [Fin.sum_univ_three]
  let t := D.kap 0
  let r := t - l
  have htr := hMtr.trans hNtr.symm
  let E := core_oneTie_shift D t htr
  have hEK : E.K = 0 := core_oneTie_shift_triple_K D hK htr
  have hMM := core_oneTie_reflection_sq D.M a D.M_herm ha hM
  have hEa (i : Fin 3) : ∑ j, E.H i j * a j = -(r : ℂ) * a i := by
    let S : OneMat := diagonal fun _ => (t : ℂ)
    change ∑ j, (D.H - S) i j * a j = _
    have hS : (∑ j, S i j * a j) = (t : ℂ) * a i := by
      simp [S, Matrix.diagonal_apply, ite_mul]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hS, hHa,
      r, Complex.ofReal_sub]
    ring
  exact core_oneTie_15B_normalized E a r hEK hc0 ha0 ha hM hMM hEa hNtr

/-- Step 15B from the spectral form of the untied multiplier with two positive signs.
The odd Ritz vector is the p-th column of U. -/
theorem core_oneTie_15B_of_ritz_form (D : CoreData) (p : Fin 3)
    (hK : CoreTriple D.kap) (hc0 : 0 < D.c 0) (ha0 : ∀ i, D.U i p ≠ 0)
    (he : ∀ i, D.e i = if i = p then -1 else 1)
    (hM : D.M = D.U * Matrix.diagonal (fun i => (D.e i : ℂ)) * D.Uᴴ) : False := by
  let a : Fin 3 → ℂ := fun i => D.U i p
  have hU := D.U_unitary
  have hUU : D.U * D.Uᴴ = 1 := mul_eq_one_comm.mp hU
  have ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1 := by
    have h := congrArg (fun X : OneMat => X p p) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  have href (i j : Fin 3) : D.M i j =
    (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j) := by
    have huu : (∑ k, D.U i k * (starRingEnd ℂ) (D.U j k)) =
        if i = j then (1 : ℂ) else 0 := by
      have h := congrArg (fun X : OneMat => X i j) hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    calc
      _ = ∑ k, (D.U i k * (D.e k : ℂ)) * (starRingEnd ℂ) (D.U j k) := by
        rw [hM, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          rfl
      _ = ∑ k, (D.U i k * (starRingEnd ℂ) (D.U j k) -
          if k = p then 2 * a i * (starRingEnd ℂ) (a j) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = p
        · subst k
          simp only [he, if_true, Complex.ofReal_neg, Complex.ofReal_one, a]
          ring
        · simp only [he, if_neg hk, Complex.ofReal_one, mul_one, sub_zero]
      _ = _ := by simp [Finset.sum_sub_distrib, huu]
  have hHU : D.H * D.U = D.U * oneDiag D.h := by
    rw [D.H_eq]
    change (D.U * oneDiag D.h * D.Uᴴ) * D.U = _
    rw [Matrix.mul_assoc (D.U * oneDiag D.h), hU, mul_one]
  have hHa (i : Fin 3) : ∑ j, D.H i j * a j = (D.h p : ℂ) * a i := by
    have h : (D.H * D.U) i p = (D.U * oneDiag D.h) i p := by rw [hHU]
    simp only [oneDiag, Matrix.mul_diagonal] at h
    rw [Matrix.mul_apply] at h
    rw [mul_comm (D.h p : ℂ) (a i)]
    exact h
  have hsignsum : ∑ i, (D.e i : ℂ) = 1 := calc
    _ = ∑ i, (1 - if i = p then (2 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = p <;> simp [he, hi] <;> norm_num
    _ = _ := by fin_cases p <;> norm_num [Finset.sum_sub_distrib, Fin.sum_univ_three]
  exact core_oneTie_15B_of_reflection D a (D.h p) hK hc0 ha0 ha href hHa hsignsum

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreOneTied

section -- RitzK3.CoreTied

/- Source draft for the tied branches of the k = 3 algebraic core. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

abbrev TiedMat := Matrix (Fin 3) (Fin 3) ℂ
abbrev tiedDiag (d : Fin 3 → ℝ) : TiedMat := diagonal fun i => (d i : ℂ)

theorem tied_diag_herm (d : Fin 3 → ℝ) : (tiedDiag d)ᴴ = tiedDiag d := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tiedDiag, Matrix.conjTranspose_apply, Complex.star_def]
  · simp [tiedDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]

theorem tied_signed (D : CoreData) (i : Fin 3) : D.e i = 1 ∨ D.e i = -1 := by
  rw [D.e_eq i]
  split <;> simp

theorem tied_flip_sign (D : CoreData) (i : Fin 3) :
    -D.e i = if D.h i < D.kap i then 1 else -1 := by
  rcases lt_or_gt_of_ne (D.delta_ne i) with h | h
  · rw [D.e_eq i, if_neg (not_lt_of_ge h.le), if_pos h, neg_neg]
  · rw [D.e_eq i, if_pos h, if_neg (not_lt_of_ge h.le)]

theorem tied_trace_neg (A P : TiedMat) :
    ((-A) * P).trace = -((A * P).trace) := by rw [neg_mul, Matrix.trace_neg]

/-- Swap the two Ritz spaces. The multipliers change sign and T becomes its adjoint. -/
noncomputable def core_tied_swap (D : CoreData) : CoreData := by
  let C := tiedDiag D.c
  let G := tiedDiag D.g
  have hC : Cᴴ = C := tied_diag_herm D.c
  have hG : Gᴴ = G := tied_diag_herm D.g
  refine {
    D with
    h := D.kap
    kap := D.h
    e := fun i => -D.e i
    H := D.K
    K := D.H
    M := -D.N
    N := -D.M
    T := D.Tᴴ
    U := D.V
    V := D.U
    U_unitary := D.V_unitary
    V_unitary := D.U_unitary
    H_eq := D.K_eq
    K_eq := D.H_eq
    h_antitone := D.kap_antitone
    kap_antitone := D.h_antitone
    delta_ne := fun i => Ne.symm (D.delta_ne i)
    e_eq := tied_flip_sign D
    mixed := ?_
    M_herm := ?_
    N_herm := ?_
    M_contraction := ?_
    N_contraction := ?_
    M_comm := ?_
    N_comm := ?_
    M_trace := ?_
    N_trace := ?_
    eqX := ?_
    eqY := ?_
    value := ?_
    no_decoupling := ?_ }
  · obtain ⟨i, j, hi, hj⟩ := D.mixed
    exact ⟨j, i, by simp [hj], by simp [hi]⟩
  · change (-D.N)ᴴ = -D.N
    rw [Matrix.conjTranspose_neg, D.N_herm.eq]
  · change (-D.M)ᴴ = -D.M
    rw [Matrix.conjTranspose_neg, D.M_herm.eq]
  · simpa only [neg_mul_neg] using D.N_contraction
  · simpa only [neg_mul_neg] using D.M_contraction
  · simp only [neg_mul, mul_neg, D.N_comm]
  · simp only [neg_mul, mul_neg, D.M_comm]
  · intro t
    rw [tied_trace_neg, D.N_trace t, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : D.kap i = t <;> simp [hi]
  · intro t
    rw [tied_trace_neg, D.M_trace t, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : D.h i = t <;> simp [hi]
  · have hy : D.N * D.T = (D.N * D.K + G) * C := D.eqY
    have he := congrArg Matrix.conjTranspose hy
    have hk : D.Kᴴ = D.K := by
      rw [D.K_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        tied_diag_herm, Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_mul, D.N_herm.eq, Matrix.conjTranspose_add,
      hC, hG, hk] at he
    change D.Tᴴ * (-D.N) = C * (D.K * (-D.N) - G)
    simp only [mul_neg]
    rw [he, ← mul_neg]
    congr 1
    abel
  · have hx : D.T * D.M = C * (D.H * D.M - G) := D.eqX
    have he := congrArg Matrix.conjTranspose hx
    have hh : D.Hᴴ = D.H := by
      rw [D.H_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        tied_diag_herm, Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_mul, D.M_herm.eq, Matrix.conjTranspose_sub,
      hC, hG, hh] at he
    change (-D.M) * D.Tᴴ = ((-D.M) * D.H + G) * C
    simp only [neg_mul]
    rw [he, ← neg_mul]
    congr 1
    abel
  · simp only [mul_neg, Matrix.trace_neg]
    linear_combination D.value
  · rintro ⟨i, hi⟩
    apply D.no_decoupling
    refine ⟨i, fun j hj => ?_⟩
    obtain ⟨hk, hh, ht, ht'⟩ := hi j hj
    change (starRingEnd ℂ) (D.T j i) = 0 at ht
    change (starRingEnd ℂ) (D.T i j) = 0 at ht'
    refine ⟨hh, hk, ?_, ?_⟩
    · by_contra hn
      exact (map_ne_zero (starRingEnd ℂ)).mpr hn ht'
    · by_contra hn
      exact (map_ne_zero (starRingEnd ℂ)).mpr hn ht

def tiedRev (i : Fin 3) : Fin 3 :=
  if i = 0 then 2 else if i = 1 then 1 else 0

theorem tied_rev_zero : tiedRev 0 = 2 := by decide
theorem tied_rev_one : tiedRev 1 = 1 := by decide
theorem tied_rev_two : tiedRev 2 = 0 := by decide

theorem tied_rev_invol (i : Fin 3) : tiedRev (tiedRev i) = i := by
  fin_cases i <;> decide

theorem tied_rev_injective : Function.Injective tiedRev := by
  intro i j h
  simpa only [tied_rev_invol] using congrArg tiedRev h

theorem tied_rev_antitone : Antitone tiedRev := by
  intro i j hij
  revert i j
  decide

theorem tied_rev_sum (f : Fin 3 → ℂ) :
    (∑ i, f (tiedRev i)) = ∑ i, f i := by
  simp only [Fin.sum_univ_three, tied_rev_zero, tied_rev_one, tied_rev_two]
  abel

def tiedRevCols (A : TiedMat) : TiedMat := fun i j => A i (tiedRev j)

theorem tied_rev_unitary (A : TiedMat) (hA : Aᴴ * A = 1) :
    (tiedRevCols A)ᴴ * tiedRevCols A = 1 := by
  ext i j
  have h := congrArg (fun B : TiedMat => B (tiedRev i) (tiedRev j)) hA
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    tiedRevCols] at h ⊢
  by_cases hij : i = j
  · subst j
    simpa only [if_true] using h
  · rw [if_neg hij]
    simpa only [if_neg (fun he => hij (tied_rev_injective he))] using h

theorem tied_rev_sandwich (Q : TiedMat) (f : Fin 3 → ℂ) :
    tiedRevCols Q * diagonal (fun i => f (tiedRev i)) * (tiedRevCols Q)ᴴ =
      Q * diagonal f * Qᴴ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, tiedRevCols]
  exact tied_rev_sum (fun k => Q i k * f k * (starRingEnd ℂ) (Q j k))

/-- Change A to -A and reverse the ordering of each Ritz basis. -/
noncomputable def core_tied_negate (D : CoreData) : CoreData := by
  let C := tiedDiag D.c
  let G := tiedDiag D.g
  have hspec (Q : TiedMat) (d : Fin 3 → ℝ) :
      -(Q * tiedDiag d * Qᴴ) =
        tiedRevCols Q * tiedDiag (fun i => -d (tiedRev i)) * (tiedRevCols Q)ᴴ := by
    simp only [tiedDiag, Complex.ofReal_neg]
    have hs := tied_rev_sandwich Q (fun i => -(d i : ℂ))
    beta_reduce at hs
    have hn : diagonal (fun i => -(d i : ℂ)) = -diagonal (fun i => (d i : ℂ)) :=
      (Matrix.diagonal_neg _).symm
    rw [hs, hn, mul_neg, neg_mul]
  have htrace (A Q : TiedMat) (d : Fin 3 → ℝ)
      (h : ∀ t : ℝ,
        (A * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
          ∑ i, if d i = t then (D.e i : ℂ) else 0) (t : ℝ) :
      ((-A) * (tiedRevCols Q * diagonal (fun i => if -d (tiedRev i) = t then (1 : ℂ) else 0) *
        (tiedRevCols Q)ᴴ)).trace = ∑ i, if -d (tiedRev i) = t then ((-D.e (tiedRev i) : ℝ) : ℂ) else 0 := by
    have he (x : ℝ) : -x = t ↔ x = -t := by constructor <;> intro hh <;> linarith only [hh]
    simp only [he, Complex.ofReal_neg]
    have hs := tied_rev_sandwich Q (fun i => if d i = -t then (1 : ℂ) else 0)
    beta_reduce at hs
    rw [hs, tied_trace_neg, h (-t), ← Finset.sum_neg_distrib]
    rw [tied_rev_sum (fun i => if d i = -t then -(D.e i : ℂ) else 0)]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : d i = -t <;> simp [hi]
  refine {
    D with
    h := fun i => -D.h (tiedRev i)
    kap := fun i => -D.kap (tiedRev i)
    e := fun i => -D.e (tiedRev i)
    H := -D.H
    K := -D.K
    M := -D.M
    N := -D.N
    T := -D.T
    U := tiedRevCols D.U
    V := tiedRevCols D.V
    U_unitary := tied_rev_unitary D.U D.U_unitary
    V_unitary := tied_rev_unitary D.V D.V_unitary
    H_eq := ?_
    K_eq := ?_
    h_antitone := fun _ _ hij => neg_le_neg (D.h_antitone (tied_rev_antitone hij))
    kap_antitone := fun _ _ hij => neg_le_neg (D.kap_antitone (tied_rev_antitone hij))
    delta_ne := ?_
    e_eq := ?_
    mixed := ?_
    M_herm := ?_
    N_herm := ?_
    M_contraction := ?_
    N_contraction := ?_
    M_comm := ?_
    N_comm := ?_
    M_trace := htrace D.M D.U D.h D.M_trace
    N_trace := htrace D.N D.V D.kap D.N_trace
    eqX := ?_
    eqY := ?_
    value := ?_
    no_decoupling := ?_ }
  · rw [D.H_eq]
    exact hspec D.U D.h
  · rw [D.K_eq]
    exact hspec D.V D.kap
  · intro i hi
    exact D.delta_ne (tiedRev i) (by linarith only [hi])
  · intro i
    simpa only [neg_lt_neg_iff] using tied_flip_sign D (tiedRev i)
  · obtain ⟨i, j, hi, hj⟩ := D.mixed
    exact ⟨tiedRev j, tiedRev i, by simp [tied_rev_invol, hj], by simp [tied_rev_invol, hi]⟩
  · change (-D.M)ᴴ = -D.M
    rw [Matrix.conjTranspose_neg, D.M_herm.eq]
  · change (-D.N)ᴴ = -D.N
    rw [Matrix.conjTranspose_neg, D.N_herm.eq]
  · simpa only [neg_mul_neg] using D.M_contraction
  · simpa only [neg_mul_neg] using D.N_contraction
  · simpa only [neg_mul_neg] using D.M_comm
  · simpa only [neg_mul_neg] using D.N_comm
  · simpa only [neg_mul_neg] using D.eqX
  · simpa only [neg_mul_neg] using D.eqY
  · simpa only [neg_mul_neg] using D.value
  · intro hs
    apply D.no_decoupling
    simpa only [Matrix.neg_apply, neg_eq_zero] using hs
theorem tied_sandwich_mul (Q A B : TiedMat) (hQ : Q * Qᴴ = 1) :
    (Qᴴ * A * Q) * (Qᴴ * B * Q) = Qᴴ * (A * B) * Q := by
  calc
    _ = Qᴴ * A * (Q * Qᴴ) * B * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, mul_one, Matrix.mul_assoc Qᴴ A B]

theorem tied_hermitian_entry {A : TiedMat} (hA : A.IsHermitian) (i j : Fin 3) :
    (starRingEnd ℂ) (A i j) = A j i :=
  congrArg (fun B : TiedMat => B j i) hA.eq

theorem tied_row_energy (B : TiedMat) (hB : B.IsHermitian)
    (hB0 : (1 - B * B).PosSemidef) (i : Fin 3) :
    (∑ j, Complex.normSq (B i j)) ≤ 1 := by
  have hd := (Complex.le_def.mp (hB0.diag_nonneg (i := i))).1
  have he : (B * B) i i = (∑ j, (Complex.normSq (B i j) : ℂ)) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← tied_hermitian_entry hB i j]
    exact Complex.mul_conj (B i j)
  have he' : (B * B) i i = ((∑ j, Complex.normSq (B i j) : ℝ) : ℂ) := by
    push_cast
    exact he
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, he', Complex.zero_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re] at hd
  exact sub_nonneg.mp hd

theorem tied_untied_multiplier (Q A : TiedMat) (d e : Fin 3 → ℝ)
    (hQ : Qᴴ * Q = 1) (hA : A.IsHermitian) (hA0 : (1 - A * A).PosSemidef)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (htie : ∀ i j, d i = d j → e i = e j)
    (htrace : ∀ t : ℝ,
      (A * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
        ∑ i, if d i = t then (e i : ℂ) else 0) :
    A = Q * tiedDiag e * Qᴴ := by
  let B := Qᴴ * A * Q
  have hQQ : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hB : B.IsHermitian := by
    change (Qᴴ * A * Q)ᴴ = Qᴴ * A * Q
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have hB0 : (1 - B * B).PosSemidef := by
    have hs := hA0.conjTranspose_mul_mul_same Q
    rw [mul_sub, sub_mul, mul_one, hQ, ← tied_sandwich_mul Q A A hQQ] at hs
    exact hs
  have hreal (i : Fin 3) : (↑(B i i).re : ℂ) = B i i :=
    Complex.conj_eq_iff_re.mp (tied_hermitian_entry hB i i)
  have hnorm (i : Fin 3) : Complex.normSq (B i i) = (B i i).re ^ 2 := by
    conv_lhs => rw [← hreal i]
    simp [Complex.normSq_apply, pow_two]
  have hbounds (i : Fin 3) : -1 ≤ (B i i).re ∧ (B i i).re ≤ 1 := by
    have hs : Complex.normSq (B i i) ≤ ∑ j, Complex.normSq (B i j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (B i j)) (Finset.mem_univ i)
    have hsq := hs.trans (tied_row_energy B hB hB0 i)
    rw [hnorm] at hsq
    constructor <;> nlinarith only [hsq, sq_nonneg ((B i i).re + 1), sq_nonneg ((B i i).re - 1)]
  have hsum (t : ℝ) :
      (∑ j, if d j = t then (B j j).re else 0) = ∑ j, if d j = t then e j else 0 := by
    let P : TiedMat := diagonal fun j => if d j = t then 1 else 0
    have ht : (B * P).trace = ∑ j, if d j = t then (e j : ℂ) else 0 := calc
      _ = (Qᴴ * (A * (Q * P))).trace := by simp only [B, Matrix.mul_assoc]
      _ = (A * (Q * P * Qᴴ)).trace := by
        rw [Matrix.trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = _ := htrace t
    have ht' := congrArg Complex.re ht
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, P, Complex.re_sum] at ht'
    convert ht' using 1 <;>
      exact Finset.sum_congr rfl (fun j _ => by by_cases hj : d j = t <;> simp [hj])
  have hdiag (i : Fin 3) : (B i i).re = e i := by
    have ht := hsum (d i)
    have zero_of_nonneg (f : Fin 3 → ℝ) (hf : ∀ j ∈ Finset.univ, 0 ≤ f j)
        (hs : ∑ j, f j = 0) : f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hs i (Finset.mem_univ i)
    rcases he i with hi | hi
    · let f : Fin 3 → ℝ := fun j => if d j = d i then e j - (B j j).re else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then e j else 0) -
            (if d j = d i then (B j j).re else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).2
        · simp [f, hj]) hs
      exact (sub_eq_zero.mp (by simpa [f] using hz)).symm
    · let f : Fin 3 → ℝ := fun j => if d j = d i then (B j j).re - e j else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then (B j j).re else 0) -
            (if d j = d i then e j else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).1
        · simp [f, hj]) hs
      exact sub_eq_zero.mp (by simpa [f] using hz)
  have hBD : B = tiedDiag e := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [tiedDiag, hdiag i] using (hreal i).symm
    · have hself : Complex.normSq (B i i) = 1 := by
        rw [hnorm, hdiag]
        rcases he i with h | h <;> rw [h] <;> norm_num
      have hs : (∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k)) + 1 ≤ 1 := calc
        _ = ∑ k, Complex.normSq (B i k) := by
          rw [← Finset.sum_erase_add Finset.univ (fun k => Complex.normSq (B i k))
            (Finset.mem_univ i), hself]
        _ ≤ 1 := tied_row_energy B hB hB0 i
      have hj : Complex.normSq (B i j) ≤ ∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k) :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (B i k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have hz : Complex.normSq (B i j) = 0 :=
        le_antisymm (by linarith only [hj, hs]) (Complex.normSq_nonneg _)
      simpa [tiedDiag, hij] using Complex.normSq_eq_zero.mp hz
  calc
    A = Q * B * Qᴴ := calc
      A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, one_mul, mul_one]
      _ = Q * B * Qᴴ := by simp only [B, Matrix.mul_assoc]
    _ = _ := by rw [hBD]


theorem tied_reflection_sq (M : TiedMat) (a : Fin 3 → ℂ)
    (hHerm : M.IsHermitian)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j)) :
    M * M = 1 := by
  have hMa (i : Fin 3) : ∑ j, M i j * a j = -a i := by
    simp only [hM, reflection_apply, ha]
    ring
  have hcol (j : Fin 3) : ∑ k, (starRingEnd ℂ) (a k) * M k j = -(starRingEnd ℂ) (a j) := by
    have h := congrArg (starRingEnd ℂ) (hMa j)
    simp only [map_sum, map_mul, map_neg, tied_hermitian_entry hHerm j] at h
    calc
      _ = ∑ k, M k j * (starRingEnd ℂ) (a k) := Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := h
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = M i j - 2 * a i * ∑ k, (starRingEnd ℂ) (a k) * M k j := by
      simpa only [hM i] using reflection_apply a (fun k => M k j) i
    _ = _ := by rw [hcol j, hM, Matrix.one_apply]; ring


theorem tied_H_herm (D : CoreData) : D.H.IsHermitian := by
  change D.Hᴴ = D.H
  rw [D.H_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    tied_diag_herm, Matrix.mul_assoc]

theorem tied_triple_trace (D : CoreData) (hK : CoreTriple D.kap) :
    D.N.trace = ∑ i, (D.e i : ℂ) := by
  have h := D.N_trace (D.kap 0)
  have hk (i : Fin 3) : (D.kap i = D.kap 0) = True := eq_true (hK i)
  have hI : (diagonal fun i => if D.kap i = D.kap 0 then (1 : ℂ) else 0) = (1 : TiedMat) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij, hk j]
  simp only [hk, if_true] at h hI
  rwa [hI, mul_one, mul_eq_one_comm.mp D.V_unitary, mul_one] at h

theorem tied_ritz_reflection (D : CoreData) (p : Fin 3)
    (he : ∀ i, D.e i = if i = p then -1 else 1)
    (hM : D.M = D.U * tiedDiag D.e * D.Uᴴ) :
    let a := fun i => D.U i p
    (∑ i, (starRingEnd ℂ) (a i) * a i = 1) ∧
    (∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j)) ∧
    (∀ i, ∑ j, D.H i j * a j = (D.h p : ℂ) * a i) := by
  let a : Fin 3 → ℂ := fun i => D.U i p
  have hU := D.U_unitary
  have hUU : D.U * D.Uᴴ = 1 := mul_eq_one_comm.mp hU
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun X : TiedMat => X p p) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  · intro i j
    have huu : (∑ k, D.U i k * (starRingEnd ℂ) (D.U j k)) =
        if i = j then (1 : ℂ) else 0 := by
      have h := congrArg (fun X : TiedMat => X i j) hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    calc
      _ = ∑ k, (D.U i k * (D.e k : ℂ)) * (starRingEnd ℂ) (D.U j k) := by
        rw [hM, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [tiedDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          rfl
      _ = ∑ k, (D.U i k * (starRingEnd ℂ) (D.U j k) -
          if k = p then 2 * a i * (starRingEnd ℂ) (a j) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = p
        · subst k
          simp only [he, if_true, Complex.ofReal_neg, Complex.ofReal_one]
          change _ = D.U i p * (starRingEnd ℂ) (D.U j p) -
            2 * D.U i p * (starRingEnd ℂ) (D.U j p)
          ring
        · simp only [he, if_neg hk, Complex.ofReal_one, mul_one, sub_zero]
      _ = _ := by
        rw [Finset.sum_sub_distrib, huu, Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p)]
  · intro i
    have hHU : D.H * D.U = D.U * tiedDiag D.h := by
      rw [D.H_eq]
      change (D.U * tiedDiag D.h * D.Uᴴ) * D.U = _
      rw [Matrix.mul_assoc (D.U * tiedDiag D.h), hU, mul_one]
    have h := congrArg (fun B : TiedMat => B i p) hHU
    beta_reduce at h
    rw [Matrix.mul_apply, tiedDiag, Matrix.mul_diagonal] at h
    exact h.trans (mul_comm _ _)

theorem tied_signsum (D : CoreData) (p : Fin 3)
    (he : ∀ i, D.e i = if i = p then -1 else 1) :
    ∑ i, (D.e i : ℂ) = 1 := calc
  _ = ∑ i, (1 - if i = p then (2 : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = p <;> simp [he, hi] <;> norm_num
  _ = _ := by fin_cases p <;> norm_num [Finset.sum_sub_distrib, Fin.sum_univ_three]

theorem tied_reflection_trace (D : CoreData) (a : Fin 3 → ℂ)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j)) :
    D.M.trace = 1 := by
  have hs : ∑ i, a i * (starRingEnd ℂ) (a i) = 1 := by
    simpa only [mul_comm (a _)] using ha
  calc
    _ = (∑ _i : Fin 3, (1 : ℂ)) - 2 * (∑ i, a i * (starRingEnd ℂ) (a i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hM, if_pos rfl]; ring
    _ = _ := by rw [hs]; norm_num [Fin.sum_univ_three]

theorem tied_T_entry (D : CoreData) (hMM : D.M * D.M = 1) (i j : Fin 3) :
    D.T i j = (D.c i : ℂ) * (D.H i j - (D.g i : ℂ) * D.M i j) := by
  let C := tiedDiag D.c
  let G := tiedDiag D.g
  have hT : D.T = C * (D.H - G * D.M) := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have h := congrArg (fun B : TiedMat => B i j) hT
  simpa only [C, G, tiedDiag, Matrix.diagonal_mul, Matrix.sub_apply] using h

theorem tied_zero_K_sym_entry (D : CoreData) (a : Fin 3 → ℂ) (hK : D.K = 0)
    (hMM : D.M * D.M = 1)
    (hM : ∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (i j : Fin 3) (hij : i ≠ j)
    (hfi : (D.g i : ℂ) * (D.c i : ℂ) ^ 2 = 0)
    (hfj : (D.g j : ℂ) * (D.c j : ℂ) ^ 2 ≠ 0) :
    D.H i j = -2 * a i * (starRingEnd ℂ) (a j) * (D.g j : ℂ) := by
  have hs := core_15B_symmetry D a hK hMM (by
    intro k l hkl
    rw [hM, if_neg hkl, zero_sub]
    ring) i j hij
  dsimp only at hs
  rw [hfi] at hs
  have hz : (D.H i j + 2 * a i * (starRingEnd ℂ) (a j) * (D.g j : ℂ)) *
      ((D.g j : ℂ) * (D.c j : ℂ) ^ 2) = 0 := by linear_combination hs
  have he := (mul_eq_zero.mp hz).resolve_right hfj
  linear_combination he

theorem tied_H_reverse (D : CoreData) (i j : Fin 3) (h : D.H i j = 0) :
    D.H j i = 0 := by
  rw [← tied_hermitian_entry (tied_H_herm D) i j, h, map_zero]

theorem tied_H_rank_rows (D : CoreData) (a : Fin 3 → ℂ)
    (i j : Fin 3) (h : D.H i j = -2 * a i * (starRingEnd ℂ) (a j) * (D.g j : ℂ)) :
    D.H j i = -2 * a j * (starRingEnd ℂ) (a i) * (D.g j : ℂ) := by
  rw [← tied_hermitian_entry (tied_H_herm D) i j, h]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem tied_zero_K_decouple (D : CoreData) (hK : D.K = 0) (hMM : D.M * D.M = 1)
    (i : Fin 3) (hH : ∀ j, j ≠ i → D.H i j = 0)
    (hT : ∀ j, j ≠ i →
      (D.c i : ℂ) * ((D.g i : ℂ) * D.M i j) = 0 ∧
      (D.c j : ℂ) * ((D.g j : ℂ) * D.M j i) = 0) : False := by
  apply D.no_decoupling
  refine ⟨i, fun j hj => ⟨hH j hj, by rw [hK, Matrix.zero_apply], ?_, ?_⟩⟩
  · rw [tied_T_entry D hMM, hH j hj, zero_sub, mul_neg, (hT j hj).1, neg_zero]
  · rw [tied_T_entry D hMM, tied_H_reverse D i j (hH j hj), zero_sub, mul_neg, (hT j hj).2, neg_zero]

theorem tied_zero_K_decouple_zero_a (D : CoreData) (a : Fin 3 → ℂ)
    (hK : D.K = 0) (hMM : D.M * D.M = 1)
    (hM : ∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (i : Fin 3) (ha : a i = 0) (hH : ∀ j, j ≠ i → D.H i j = 0) : False := by
  apply tied_zero_K_decouple D hK hMM i hH
  intro j hj
  constructor
  · simp [hM, ha, Ne.symm hj]
  · simp [hM, ha, hj]

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreTied

section -- RitzK3.CoreTiedA

/- Step 15 (odd value tied on exactly one side): normalised entry-level data and the
identities (a), (R), (Sym), (e), (f), (Z), then case 15C. Indices 0,1,2 are the paper's 1,2,3. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- Normal form of step 15 after the shift: `M = 1 - 2 a a*`, `H a = -r a`, `K = q h h*`.
`q = 0` is the triple tie, where `h` carries no information. -/
structure TiedData where
  c : Fin 3 → ℝ
  g : Fin 3 → ℝ
  H : Fin 3 → Fin 3 → ℂ
  N : Fin 3 → Fin 3 → ℂ
  a : Fin 3 → ℂ
  h : Fin 3 → ℂ
  r : ℝ
  q : ℝ
  Y : Fin 3 → Fin 3 → ℂ
  c0 : 0 ≤ c 0
  c01 : c 0 < c 1
  c12 : c 1 < c 2
  g01 : g 1 < g 0
  g1 : 0 < g 1
  g2 : g 2 = 0
  r_pos : 0 < r
  qr : q + r ≠ 0
  Hh : ∀ i j, conj (H i j) = H j i
  Nh : ∀ i j, conj (N i j) = N j i
  /-- `Y = T = C (H - G M)` -/
  Yeq : ∀ i j, Y i j = c i * (H i j - g i * ((if i = j then 1 else 0) - 2 * a i * conj (a j)))
  ha : conj (a 0) * a 0 + conj (a 1) * a 1 + conj (a 2) * a 2 = 1
  Ha : ∀ i, H i 0 * a 0 + H i 1 * a 1 + H i 2 * a 2 = -(r : ℂ) * a i
  key : ∀ i j, N i 0 * Y 0 j + N i 1 * Y 1 j + N i 2 * Y 2 j =
    q * h i * (conj (h j) * c j) + if i = j then (c j : ℂ) * g j else 0
  trN : N 0 0 + N 1 1 + N 2 2 = 1
  val : H 0 0 + H 1 1 + H 2 2 + 2 * r - q = 2 * (g 0 + g 1)
  Ndiag : ∀ i, (N i i).re ≤ 1
  hn : q ≠ 0 → conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1
  Nfix : q ≠ 0 → ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i
  low : q < 0 → ∃ (l : ℝ) (w : Fin 3 → ℂ), l < -r ∧ (∃ i, w i ≠ 0) ∧
    ∀ i, H i 0 * w 0 + H i 1 * w 1 + H i 2 * w 2 = (l : ℂ) * w i
  nodec : ∀ i, (∀ j, j ≠ i → H i j = 0 ∧ q * h i * conj (h j) = 0 ∧ Y i j = 0 ∧ Y j i = 0) → False

namespace TiedData

variable (D : TiedData)

theorem c1pos : 0 < D.c 1 := D.c0.trans_lt D.c01
theorem c2pos : 0 < D.c 2 := D.c1pos.trans D.c12
theorem g0pos : 0 < D.g 0 := D.g1.trans D.g01
theorem c1ne : (D.c 1 : ℂ) ≠ 0 := by exact_mod_cast D.c1pos.ne'
theorem c2ne : (D.c 2 : ℂ) ≠ 0 := by exact_mod_cast D.c2pos.ne'
theorem g0ne : (D.g 0 : ℂ) ≠ 0 := by exact_mod_cast D.g0pos.ne'
theorem g1ne : (D.g 1 : ℂ) ≠ 0 := by exact_mod_cast D.g1.ne'
theorem g2c : (D.g 2 : ℂ) = 0 := by rw [D.g2, Complex.ofReal_zero]
theorem csq_ne : (D.c 1 : ℂ) ^ 2 - (D.c 0 : ℂ) ^ 2 ≠ 0 := by
  have h : D.c 1 ^ 2 - D.c 0 ^ 2 ≠ 0 := by nlinarith [D.c0, D.c01]
  exact_mod_cast h

theorem Yoff {i j : Fin 3} (hij : i ≠ j) :
    D.Y i j = D.c i * (D.H i j + 2 * D.g i * D.a i * conj (D.a j)) := by
  rw [D.Yeq, if_neg hij]; ring

theorem Ydiag (i : Fin 3) :
    D.Y i i = D.c i * (D.H i i - D.g i + 2 * D.g i * D.a i * conj (D.a i)) := by
  rw [D.Yeq, if_pos rfl]; ring

theorem conjz {x : ℂ} (h : conj x = 0) : x = 0 := (map_eq_zero (starRingEnd ℂ)).mp h

theorem Hrev {i j : Fin 3} (h : D.H i j = 0) : D.H j i = 0 := by
  rw [← D.Hh i j, h, map_zero]

theorem delta_sum (y : Fin 3 → ℂ) (j : Fin 3) (x : ℂ) :
    y 0 * (if 0 = j then x else 0) + y 1 * (if 1 = j then x else 0) +
      y 2 * (if 2 = j then x else 0) = y j * x := by
  fin_cases j <;> simp

/-- (R), adjoint form. -/
theorem idR (hq : D.q ≠ 0) (j : Fin 3) :
    conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j + conj (D.h 2) * D.Y 2 j =
      (D.q + D.g j) * (conj (D.h j) * D.c j) := by
  have f (k : Fin 3) := congrArg conj (D.Nfix hq k)
  simp only [map_add, map_mul, D.Nh] at f
  have d := delta_sum (fun k => conj (D.h k)) j (D.c j * D.g j)
  beta_reduce at d
  linear_combination conj (D.h 0) * D.key 0 j + conj (D.h 1) * D.key 1 j +
    conj (D.h 2) * D.key 2 j - D.Y 0 j * f 0 - D.Y 1 j * f 1 - D.Y 2 j * f 2 + d +
    D.q * (conj (D.h j) * D.c j) * D.hn hq

/-- `T a = C (G - r) a`. -/
theorem Ya (i : Fin 3) :
    D.Y i 0 * D.a 0 + D.Y i 1 * D.a 1 + D.Y i 2 * D.a 2 = D.c i * (D.g i - D.r) * D.a i := by
  have d := delta_sum D.a i 1
  have e (j : Fin 3) : (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 := by
    simp only [eq_comm]
  simp only [D.Yeq, e]
  linear_combination D.c i * D.Ha i - D.c i * D.g i * d + 2 * D.c i * D.g i * D.a i * D.ha

/-- (a): `h* C a = 0`. -/
theorem idA (hq : D.q ≠ 0) :
    conj (D.h 0) * D.c 0 * D.a 0 + conj (D.h 1) * D.c 1 * D.a 1 +
      conj (D.h 2) * D.c 2 * D.a 2 = 0 := by
  have hqr : (D.q : ℂ) + D.r ≠ 0 := by exact_mod_cast D.qr
  apply (mul_eq_zero.mp _).resolve_left hqr
  linear_combination conj (D.h 0) * D.Ya 0 + conj (D.h 1) * D.Ya 1 + conj (D.h 2) * D.Ya 2 -
    D.a 0 * D.idR hq 0 - D.a 1 * D.idR hq 1 - D.a 2 * D.idR hq 2

/-- (Sym). -/
theorem sym {i j : Fin 3} (hij : i ≠ j) :
    D.H i j * (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) +
      2 * D.a i * conj (D.a j) * (D.g j * (D.g j * D.c j ^ 2) - D.g i * (D.g i * D.c i ^ 2)) +
      D.q * (D.g i - D.g j) * (D.c i * D.h i) * (D.c j * conj (D.h j)) = 0 := by
  have k1 (k : Fin 3) := D.key k j
  have k2 (k : Fin 3) := congrArg conj (D.key k i)
  simp only [map_add, map_mul, D.Nh, Complex.conj_conj, Complex.conj_ofReal, apply_ite conj,
    map_zero] at k2
  have d1 := delta_sum (fun k => conj (D.Y k i)) j (D.c j * D.g j)
  have d2 := delta_sum (fun k => D.Y k j) i (D.c i * D.g i)
  beta_reduce at d1 d2
  have r1 : (D.q : ℂ) * (conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j +
      conj (D.h 2) * D.Y 2 j) = D.q * ((D.q + D.g j) * (conj (D.h j) * D.c j)) := by
    by_cases hq : D.q = 0
    · simp [hq]
    · rw [D.idR hq j]
  have r2 : (D.q : ℂ) * (D.h 0 * conj (D.Y 0 i) + D.h 1 * conj (D.Y 1 i) +
      D.h 2 * conj (D.Y 2 i)) = D.q * ((D.q + D.g i) * (D.h i * D.c i)) := by
    by_cases hq : D.q = 0
    · simp [hq]
    · have := congrArg conj (D.idR hq i)
      simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal] at this
      rw [this]
  have y1 : conj (D.Y j i) = D.c j * (D.H i j + 2 * D.g j * D.a i * conj (D.a j)) := by
    rw [D.Yoff (Ne.symm hij)]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat, D.Hh]
    ring
  have y2 := D.Yoff hij
  rw [y1] at d1
  rw [y2] at d2
  linear_combination -(conj (D.Y 0 i) * k1 0 + conj (D.Y 1 i) * k1 1 + conj (D.Y 2 i) * k1 2) +
    (D.Y 0 j * k2 0 + D.Y 1 j * k2 1 + D.Y 2 j * k2 2) - d1 + d2 -
    (conj (D.h j) * D.c j) * r2 + (D.h i * D.c i) * r1

/-- (e), without division: `c_i^2 T_i2 = c_i q p_i conj p_2`. -/
theorem idE {i : Fin 3} (hi : i ≠ 2) :
    (D.c i : ℂ) ^ 2 * (D.H i 2 + 2 * D.g i * D.a i * conj (D.a 2)) =
      D.q * (D.c i * D.h i) * (D.c 2 * conj (D.h 2)) := by
  have hg : (D.g i : ℂ) ≠ 0 := by
    fin_cases i
    · exact D.g0ne
    · exact D.g1ne
    · exact (hi rfl).elim
  have s := D.sym hi
  rw [D.g2c] at s
  apply mul_left_cancel₀ hg
  linear_combination -s

theorem idE' {i : Fin 3} (hi : i ≠ 2) :
    (D.c i : ℂ) ^ 2 * (D.H 2 i + 2 * D.g i * D.a 2 * conj (D.a i)) =
      D.q * (D.c i * conj (D.h i)) * (D.c 2 * D.h 2) := by
  have h := congrArg conj (D.idE hi)
  simp only [map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal, map_ofNat,
    D.Hh] at h
  linear_combination h

/-- Two rows killing two orthogonal nonzero vectors are parallel. -/
theorem minor_zero (x y h u : Fin 3 → ℂ) (i j k : Fin 3)
    (hx : x i * h i + x j * h j + x k * h k = 0) (hy : y i * h i + y j * h j + y k * h k = 0)
    (ux : x i * u i + x j * u j + x k * u k = 0) (uy : y i * u i + y j * u j + y k * u k = 0)
    (ho : conj (h i) * u i + conj (h j) * u j + conj (h k) * u k = 0)
    (h0 : ¬ (h i = 0 ∧ h j = 0 ∧ h k = 0)) (u0 : ¬ (u i = 0 ∧ u j = 0 ∧ u k = 0)) :
    x i * y j - x j * y i = 0 := by
  by_contra hm
  set m := x i * y j - x j * y i with hmdef
  set mi := x j * y k - x k * y j with hmi
  set mj := x k * y i - x i * y k with hmj
  have hi : h i * m = h k * mi := by rw [hmdef, hmi]; linear_combination y j * hx - x j * hy
  have hj : h j * m = h k * mj := by rw [hmdef, hmj]; linear_combination x i * hy - y i * hx
  have ui : u i * m = u k * mi := by rw [hmdef, hmi]; linear_combination y j * ux - x j * uy
  have uj : u j * m = u k * mj := by rw [hmdef, hmj]; linear_combination x i * uy - y i * ux
  have hk0 : h k ≠ 0 := fun hz => h0 ⟨by simpa [hz, hm] using hi, by simpa [hz, hm] using hj, hz⟩
  have uk0 : u k ≠ 0 := fun hz => u0 ⟨by simpa [hz, hm] using ui, by simpa [hz, hm] using uj, hz⟩
  have ci := congrArg conj hi
  have cj := congrArg conj hj
  simp only [map_mul] at ci cj
  have hs : conj (h k) * u k * (conj mi * mi + conj mj * mj + conj m * m) = 0 := by
    linear_combination conj m * m * ho - conj (h i) * conj m * ui - conj (h j) * conj m * uj -
      u k * mi * ci - u k * mj * cj
  have hs' := (mul_eq_zero.mp hs).resolve_left
    (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hk0) uk0)
  simp only [← Complex.normSq_eq_conj_mul_self] at hs'
  have hr : Complex.normSq mi + Complex.normSq mj + Complex.normSq m = 0 := by exact_mod_cast hs'
  have := Complex.normSq_pos.mpr hm
  linarith [Complex.normSq_nonneg mi, Complex.normSq_nonneg mj]

theorem h_ne (hq : D.q ≠ 0) : ¬ (D.h 0 = 0 ∧ D.h 1 = 0 ∧ D.h 2 = 0) := by
  rintro ⟨a, b, c⟩
  simpa [a, b, c] using D.hn hq

/-- If `N` kills a nonzero vector then `N = h h*`. -/
theorem N_rank_one (hq : D.q ≠ 0) (u : Fin 3 → ℂ) (u0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hu : ∀ i, D.N i 0 * u 0 + D.N i 1 * u 1 + D.N i 2 * u 2 = 0) (i j : Fin 3) :
    D.N i j = D.h i * conj (D.h j) := by
  have f (k : Fin 3) := congrArg conj (D.Nfix hq k)
  simp only [map_add, map_mul, D.Nh] at f
  have ho : conj (D.h 0) * u 0 + conj (D.h 1) * u 1 + conj (D.h 2) * u 2 = 0 := by
    linear_combination conj (D.h 0) * hu 0 + conj (D.h 1) * hu 1 + conj (D.h 2) * hu 2 -
      u 0 * f 0 - u 1 * f 1 - u 2 * f 2
  let P : Fin 3 → Fin 3 → ℂ := fun i j => D.N i j - D.h i * conj (D.h j)
  have Pu (i : Fin 3) : P i 0 * u 0 + P i 1 * u 1 + P i 2 * u 2 = 0 := by
    simp only [P]; linear_combination hu i - D.h i * ho
  have Ph (i : Fin 3) : P i 0 * D.h 0 + P i 1 * D.h 1 + P i 2 * D.h 2 = 0 := by
    simp only [P]; linear_combination D.Nfix hq i - D.h i * D.hn hq
  have Pc (i j : Fin 3) : conj (P i j) = P j i := by
    simp only [P, map_sub, map_mul, D.Nh, Complex.conj_conj]; ring
  have Pt : P 0 0 + P 1 1 + P 2 2 = 0 := by
    simp only [P]; linear_combination D.trN - D.hn hq
  have m01 := minor_zero (P 0) (P 1) D.h u 0 1 2 (Ph 0) (Ph 1) (Pu 0) (Pu 1) ho (D.h_ne hq) u0
  have m02 := minor_zero (P 0) (P 2) D.h u 0 2 1 (by linear_combination Ph 0)
    (by linear_combination Ph 2) (by linear_combination Pu 0) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => D.h_ne hq ⟨t.1, t.2.2, t.2.1⟩)
    (fun t => u0 ⟨t.1, t.2.2, t.2.1⟩)
  have m12 := minor_zero (P 1) (P 2) D.h u 1 2 0 (by linear_combination Ph 1)
    (by linear_combination Ph 2) (by linear_combination Pu 1) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => D.h_ne hq ⟨t.2.2, t.1, t.2.1⟩)
    (fun t => u0 ⟨t.2.2, t.1, t.2.1⟩)
  have hs : ∑ i, ∑ j, conj (P i j) * P i j = 0 := by
    simp only [Fin.sum_univ_three, Pc]
    linear_combination (P 0 0 + P 1 1 + P 2 2) * Pt - 2 * m01 - 2 * m02 - 2 * m12
  simp only [← Complex.normSq_eq_conj_mul_self] at hs
  have hr : ∑ i, ∑ j, Complex.normSq (P i j) = 0 := by exact_mod_cast hs
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (P i j))).mp hr i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Complex.normSq_nonneg (P i j))).mp h1 j (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)

/-- (f): then `h` is a multiple of `e_1`, and this needs `c_0 = 0`. -/
theorem idF (hq : D.q ≠ 0) (u : Fin 3 → ℂ) (u0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hu : ∀ i, D.N i 0 * u 0 + D.N i 1 * u 1 + D.N i 2 * u 2 = 0) :
    D.h 0 = 0 ∧ D.h 2 = 0 ∧ D.c 0 = 0 := by
  have hN := D.N_rank_one hq u u0 hu
  let s : Fin 3 → ℂ := fun j => conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j +
    conj (D.h 2) * D.Y 2 j - D.q * (conj (D.h j) * D.c j)
  have hs (i j : Fin 3) : D.h i * s j = if i = j then (D.c j : ℂ) * D.g j else 0 := by
    have k := D.key i j
    simp only [hN] at k
    simp only [s]
    linear_combination k
  have h11 := hs 1 1
  rw [if_pos rfl] at h11
  have hne : D.h 1 * s 1 ≠ 0 := by rw [h11]; exact mul_ne_zero D.c1ne D.g1ne
  have s1 := right_ne_zero_of_mul hne
  have h1 := left_ne_zero_of_mul hne
  have h01 := hs 0 1
  rw [if_neg (by decide)] at h01
  have h21 := hs 2 1
  rw [if_neg (by decide)] at h21
  have z0 := (mul_eq_zero.mp h01).resolve_right s1
  refine ⟨z0, (mul_eq_zero.mp h21).resolve_right s1, ?_⟩
  have h00 := hs 0 0
  rw [if_pos rfl, z0, zero_mul] at h00
  exact_mod_cast (mul_eq_zero.mp h00.symm).resolve_right D.g0ne

/-- Decoupling at a coordinate where `a_i conj a_j` vanishes. -/
theorem dec (i : Fin 3) (H1 : ∀ j, j ≠ i → D.H i j = 0)
    (H2 : ∀ j, j ≠ i → (D.q : ℂ) * D.h i * conj (D.h j) = 0)
    (H3 : ∀ j, j ≠ i → D.a i * conj (D.a j) = 0) : False := by
  apply D.nodec i
  intro j hj
  have e := congrArg conj (H3 j hj)
  simp only [map_mul, map_zero, Complex.conj_conj] at e
  refine ⟨H1 j hj, H2 j hj, ?_, ?_⟩
  · rw [D.Yoff (Ne.symm hj), H1 j hj]; linear_combination 2 * D.c i * D.g i * H3 j hj
  · rw [D.Yoff hj, D.Hrev (H1 j hj)]; linear_combination 2 * D.c j * D.g j * e

theorem qh_zero {i : Fin 3} (hc : (D.c i : ℂ) ≠ 0)
    (h : D.q ≠ 0 → conj (D.h i) * D.c i * D.a i = 0) (ha : D.a i ≠ 0) :
    (D.q : ℂ) * D.h i = 0 := by
  by_cases hq : D.q = 0
  · simp [hq]
  · have := (mul_eq_zero.mp ((mul_eq_zero.mp (h hq)).resolve_right ha)).resolve_right hc
    rw [conjz this, mul_zero]

/-- `a` is supported at one coordinate with nonzero cosine. -/
theorem single (i : Fin 3) (hc : (D.c i : ℂ) ≠ 0) (hz : ∀ j, j ≠ i → D.a j = 0) : False := by
  have hsum (f : Fin 3 → ℂ) : f 0 * D.a 0 + f 1 * D.a 1 + f 2 * D.a 2 = f i * D.a i := by
    have : ∑ j, f j * D.a j = f i * D.a i :=
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero])
        (fun h => (h (Finset.mem_univ i)).elim)
    rwa [Fin.sum_univ_three] at this
  have hai : D.a i ≠ 0 := by
    intro h0
    have := (hsum (fun j => conj (D.a j))).symm.trans D.ha
    simp [h0] at this
  have qh := D.qh_zero hc (fun hq => (hsum (fun j => conj (D.h j) * D.c j)).symm.trans (D.idA hq)) hai
  have hH (j : Fin 3) (hj : j ≠ i) : D.H j i = 0 := by
    have := (hsum (D.H j)).symm.trans (D.Ha j)
    rw [hz j hj, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hai
  exact D.dec i (fun j hj => D.Hrev (hH j hj)) (fun j _ => by rw [qh, zero_mul])
    (fun j hj => by rw [hz j hj, map_zero, mul_zero])

/-- 15C, zero at coordinate 2. -/
theorem case15C_two (hc : (D.c 0 : ℂ) ≠ 0) (h2 : D.a 2 = 0) : False := by
  by_cases a0 : D.a 0 = 0
  · exact D.single 1 D.c1ne (fun j hj => by fin_cases j <;> first | exact a0 | exact h2 | exact (hj rfl).elim)
  by_cases a1 : D.a 1 = 0
  · exact D.single 0 hc (fun j hj => by fin_cases j <;> first | exact a1 | exact h2 | exact (hj rfl).elim)
  have e0 := D.idE' (by decide : (0 : Fin 3) ≠ 2)
  have e1 := D.idE' (by decide : (1 : Fin 3) ≠ 2)
  simp only [h2, mul_zero, zero_mul, add_zero] at e0 e1
  have hp (i : Fin 3) (hi : i ≠ 2) : (D.q : ℂ) * D.h 2 * conj (D.h i) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    have ia := D.idA hq
    have row := D.Ha 2
    simp only [h2, mul_zero, add_zero] at ia row
    have hz : (D.q : ℂ) * D.h 2 * conj (D.h 0) * (D.c 0 * D.a 0 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2)) = 0 := by
      linear_combination D.c 0 ^ 2 * D.c 1 ^ 2 * row - D.c 1 ^ 2 * D.a 0 * e0 -
        D.c 0 ^ 2 * D.a 1 * e1 - D.q * D.h 2 * D.c 2 * D.c 0 ^ 2 * ia
    have h0 := (mul_eq_zero.mp hz).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc a0) D.c2ne) D.csq_ne)
    have h1 : (D.q : ℂ) * D.h 2 * conj (D.h 1) = 0 := by
      apply (mul_eq_zero.mp (_ : _ * (D.c 1 * D.a 1) = 0)).resolve_right (mul_ne_zero D.c1ne a1)
      linear_combination D.q * D.h 2 * ia - D.c 0 * D.a 0 * h0
    fin_cases i
    · exact h0
    · exact h1
    · exact (hi rfl).elim
  apply D.dec 2 _ hp (fun j _ => by rw [h2, zero_mul])
  intro j hj
  fin_cases j
  · change D.H 2 0 = 0
    apply (mul_eq_zero.mp (_ : (D.c 0 : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hc)
    linear_combination e0 + D.c 0 * D.c 2 * hp 0 (by decide)
  · change D.H 2 1 = 0
    apply (mul_eq_zero.mp (_ : (D.c 1 : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 D.c1ne)
    linear_combination e1 + D.c 1 * D.c 2 * hp 1 (by decide)
  · exact (hj rfl).elim

/-- 15C, zero at coordinate `i = 0` or `1`; `j` is the other one. -/
theorem case15C_low (i j : Fin 3) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (hc : (D.c 0 : ℂ) ≠ 0) (hi : D.a i = 0) (hj : D.a j ≠ 0) (h2 : D.a 2 ≠ 0) : False := by
  have i2 : i ≠ 2 := by rcases hij with h | h <;> rw [h.1] <;> decide
  have ne : i ≠ j := by rcases hij with h | h <;> rw [h.1, h.2] <;> decide
  have ci : (D.c i : ℂ) ≠ 0 := by rcases hij with h | h <;> rw [h.1]; exacts [hc, D.c1ne]
  have cj : (D.c j : ℂ) ≠ 0 := by rcases hij with h | h <;> rw [h.2]; exacts [D.c1ne, hc]
  have gj : (D.g j : ℂ) ≠ 0 := by rcases hij with h | h <;> rw [h.2]; exacts [D.g1ne, D.g0ne]
  have cd : (D.c j : ℂ) ^ 2 - D.c i ^ 2 ≠ 0 := by
    rcases hij with h | h <;> rw [h.1, h.2]
    · exact D.csq_ne
    · intro h0; exact D.csq_ne (by linear_combination -h0)
  have cover (k : Fin 3) (hk : k ≠ i) : k = j ∨ k = 2 := by
    rcases hij with h | h <;> rw [h.1] at hk <;> rw [h.2] <;> revert hk <;> revert k <;> decide
  have e := D.idE i2
  have s := D.sym ne
  have row : D.H i j * D.a j + D.H i 2 * D.a 2 = 0 := by
    have := D.Ha i
    rcases hij with h | h <;> rw [h.1] at this hi ⊢ <;> rw [h.2] <;> rw [hi] at this <;>
      linear_combination this
  simp only [hi, mul_zero, zero_mul, add_zero] at e s
  have hp : (D.q : ℂ) * D.h i * conj (D.h j) = 0 ∧ (D.q : ℂ) * D.h i * conj (D.h 2) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    have ia : conj (D.h j) * D.c j * D.a j + conj (D.h 2) * D.c 2 * D.a 2 = 0 := by
      have := D.idA hq
      rcases hij with h | h <;> rw [h.1] at hi <;> rw [h.2] <;> rw [hi] at this <;>
        linear_combination this
    have hz : (D.q : ℂ) * D.h i * conj (D.h j) *
        (D.c i * D.c j * D.a j * D.g j * (D.c j ^ 2 - D.c i ^ 2)) = 0 := by
      linear_combination D.c i ^ 2 * D.a j * s -
        (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) * D.c i ^ 2 * row +
        (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) * D.a 2 * e +
        (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) * D.q * D.c i * D.h i * ia
    have h1 := (mul_eq_zero.mp hz).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ci cj) hj) gj) cd)
    refine ⟨h1, ?_⟩
    apply (mul_eq_zero.mp (_ : _ * (D.c 2 * D.a 2) = 0)).resolve_right (mul_ne_zero D.c2ne h2)
    linear_combination D.q * D.h i * ia - D.c j * D.a j * h1
  have H2 : D.H i 2 = 0 := by
    apply (mul_eq_zero.mp (_ : (D.c i : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 ci)
    linear_combination e + D.c i * D.c 2 * hp.2
  have Hj : D.H i j = 0 := by
    rw [H2, zero_mul, add_zero] at row
    exact (mul_eq_zero.mp row).resolve_right hj
  apply D.dec i _ _ (fun j _ => by rw [hi, zero_mul])
  · intro k hk
    rcases cover k hk with rfl | rfl
    exacts [Hj, H2]
  · intro k hk
    rcases cover k hk with rfl | rfl
    exacts [hp.1, hp.2]

/-- 15C: with `c_0 > 0` every `a_i` is nonzero. -/
theorem case15C (hc : (D.c 0 : ℂ) ≠ 0) (i : Fin 3) : D.a i ≠ 0 := by
  intro hi
  have h2 : D.a 2 ≠ 0 := D.case15C_two hc
  by_cases h0 : D.a 0 = 0
  · by_cases h1 : D.a 1 = 0
    · exact D.single 2 D.c2ne (fun j hj => by
        fin_cases j <;> first | exact h0 | exact h1 | exact (hj rfl).elim)
    · exact D.case15C_low 0 1 (Or.inl ⟨rfl, rfl⟩) hc h0 h1 h2
  · by_cases h1 : D.a 1 = 0
    · exact D.case15C_low 1 0 (Or.inr ⟨rfl, rfl⟩) hc h1 h0 h2
    · fin_cases i
      exacts [h0 hi, h1 hi, h2 hi]

end TiedData
end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreTiedA

section -- RitzK3.CoreBothA

/- Step 16a (odd value tied on both sides): normalised data, the mirror symmetry,
inverse multipliers, identity (I). Indices 0,1,2 are the paper's 1,2,3. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- Normal form of step 16a: `H = -r + P f f*`, `K = -Q h h*`, `Y` stands for `T`. -/
structure BothData where
  c : Fin 3 → ℝ
  g : Fin 3 → ℝ
  f : Fin 3 → ℂ
  h : Fin 3 → ℂ
  M : Fin 3 → Fin 3 → ℂ
  N : Fin 3 → Fin 3 → ℂ
  Y : Fin 3 → Fin 3 → ℂ
  r : ℝ
  P : ℝ
  Q : ℝ
  c0 : 0 ≤ c 0
  c01 : c 0 < c 1
  c12 : c 1 < c 2
  g01 : g 1 < g 0
  g1 : 0 < g 1
  g2 : g 2 = 0
  r_pos : 0 < r
  P_pos : 0 < P
  Q_pos : 0 < Q
  val : P + Q - r = 2 * (g 0 + g 1)
  Mh : ∀ i j, conj (M i j) = M j i
  Nh : ∀ i j, conj (N i j) = N j i
  trM : M 0 0 + M 1 1 + M 2 2 = 1
  trN : N 0 0 + N 1 1 + N 2 2 = 1
  hf : conj (f 0) * f 0 + conj (f 1) * f 1 + conj (f 2) * f 2 = 1
  hh : conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1
  Mf : ∀ i, M i 0 * f 0 + M i 1 * f 1 + M i 2 * f 2 = f i
  Nf : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i
  eqX : ∀ i j, Y i 0 * M 0 j + Y i 1 * M 1 j + Y i 2 * M 2 j =
    c i * (-(r : ℂ) * M i j + P * f i * conj (f j)) - if i = j then (c j : ℂ) * g j else 0
  eqY : ∀ i j, N i 0 * Y 0 j + N i 1 * Y 1 j + N i 2 * Y 2 j =
    (-(Q : ℂ) * h i * conj (h j)) * c j + if i = j then (c j : ℂ) * g j else 0
  nodec : ∀ i, (∀ j, j ≠ i → f i * conj (f j) = 0 ∧ h i * conj (h j) = 0 ∧
    Y i j = 0 ∧ Y j i = 0) → False

/-- A Hermitian `N` with `N h = h`, `tr N = 1` that kills a nonzero vector is `h h*`. -/
theorem both_rank_one (N : Fin 3 → Fin 3 → ℂ) (h u : Fin 3 → ℂ)
    (Nh : ∀ i j, conj (N i j) = N j i) (tr : N 0 0 + N 1 1 + N 2 2 = 1)
    (hh : conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1)
    (Nf : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i)
    (u0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hu : ∀ i, N i 0 * u 0 + N i 1 * u 1 + N i 2 * u 2 = 0) (i j : Fin 3) :
    N i j = h i * conj (h j) := by
  have h0 : ¬ (h 0 = 0 ∧ h 1 = 0 ∧ h 2 = 0) := by
    rintro ⟨a, b, c⟩
    simp [a, b, c] at hh
  have f (k : Fin 3) := congrArg conj (Nf k)
  simp only [map_add, map_mul, Nh] at f
  have ho : conj (h 0) * u 0 + conj (h 1) * u 1 + conj (h 2) * u 2 = 0 := by
    linear_combination conj (h 0) * hu 0 + conj (h 1) * hu 1 + conj (h 2) * hu 2 -
      u 0 * f 0 - u 1 * f 1 - u 2 * f 2
  let P : Fin 3 → Fin 3 → ℂ := fun i j => N i j - h i * conj (h j)
  have Pu (i : Fin 3) : P i 0 * u 0 + P i 1 * u 1 + P i 2 * u 2 = 0 := by
    simp only [P]; linear_combination hu i - h i * ho
  have Ph (i : Fin 3) : P i 0 * h 0 + P i 1 * h 1 + P i 2 * h 2 = 0 := by
    simp only [P]; linear_combination Nf i - h i * hh
  have Pc (i j : Fin 3) : conj (P i j) = P j i := by
    simp only [P, map_sub, map_mul, Nh, Complex.conj_conj]; ring
  have Pt : P 0 0 + P 1 1 + P 2 2 = 0 := by
    simp only [P]; linear_combination tr - hh
  have m01 := TiedData.minor_zero (P 0) (P 1) h u 0 1 2 (Ph 0) (Ph 1) (Pu 0) (Pu 1) ho h0 u0
  have m02 := TiedData.minor_zero (P 0) (P 2) h u 0 2 1 (by linear_combination Ph 0)
    (by linear_combination Ph 2) (by linear_combination Pu 0) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => h0 ⟨t.1, t.2.2, t.2.1⟩)
    (fun t => u0 ⟨t.1, t.2.2, t.2.1⟩)
  have m12 := TiedData.minor_zero (P 1) (P 2) h u 1 2 0 (by linear_combination Ph 1)
    (by linear_combination Ph 2) (by linear_combination Pu 1) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => h0 ⟨t.2.2, t.1, t.2.1⟩)
    (fun t => u0 ⟨t.2.2, t.1, t.2.1⟩)
  have hs : ∑ i, ∑ j, conj (P i j) * P i j = 0 := by
    simp only [Fin.sum_univ_three, Pc]
    linear_combination (P 0 0 + P 1 1 + P 2 2) * Pt - 2 * m01 - 2 * m02 - 2 * m12
  simp only [← Complex.normSq_eq_conj_mul_self] at hs
  have hr : ∑ i, ∑ j, Complex.normSq (P i j) = 0 := by exact_mod_cast hs
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (P i j))).mp hr i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Complex.normSq_nonneg (P i j))).mp h1 j (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)

/-- Either `N = h h*`, or `N` has a Hermitian inverse `V` with `V h = h`, `tr V = 1`. -/
theorem both_inverse (N : Fin 3 → Fin 3 → ℂ) (h : Fin 3 → ℂ)
    (Nh : ∀ i j, conj (N i j) = N j i) (tr : N 0 0 + N 1 1 + N 2 2 = 1)
    (hh : conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1)
    (Nf : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i) :
    (∀ i j, N i j = h i * conj (h j)) ∨
    ∃ V : Fin 3 → Fin 3 → ℂ, (∀ i j, conj (V i j) = V j i) ∧ V 0 0 + V 1 1 + V 2 2 = 1 ∧
      (∀ i, V i 0 * h 0 + V i 1 * h 1 + V i 2 * h 2 = h i) ∧
      (∀ i j, N i 0 * V 0 j + N i 1 * V 1 j + N i 2 * V 2 j = if i = j then 1 else 0) ∧
      (∀ i j, V i 0 * N 0 j + V i 1 * N 1 j + V i 2 * N 2 j = if i = j then 1 else 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of N
  by_cases hd : A.det = 0
  · left
    obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    refine both_rank_one N h u Nh tr hh Nf ?_ ?_
    · rintro ⟨a, b, c⟩
      apply u0
      funext i
      fin_cases i
      exacts [a, b, c]
    · intro i
      have := congrFun hu i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      exact this
  right
  have hun : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have r1 := Matrix.mul_nonsing_inv A hun
  have r2 := Matrix.nonsing_inv_mul A hun
  have hA : A.IsHermitian := by
    ext i j
    exact Nh j i
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → Fin 3 → ℂ, ∀ i j, B i j = (A⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) i j :=
    ⟨fun i j => (A⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) i j, fun _ _ => rfl⟩
  have e1 (i j : Fin 3) : N i 0 * B 0 j + N i 1 * B 1 j + N i 2 * B 2 j =
      if i = j then 1 else 0 := by
    have := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ => B i j) r1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    simp only [hB]
    exact this
  have e2 (i j : Fin 3) : B i 0 * N 0 j + B i 1 * N 1 j + B i 2 * N 2 j =
      if i = j then 1 else 0 := by
    have := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ => B i j) r2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    simp only [hB]
    exact this
  refine ⟨B, fun i j => ?_, ?_, fun i => ?_, e1, e2⟩
  · rw [hB, hB]
    exact congrFun (congrFun hA.inv.eq j) i
  · -- `det (1 - N) = 0` gives `e2 = det`, and the trace of the adjugate is `e2`
    have hz : (1 - A).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨h, ?_, ?_⟩
      · intro hz
        simp [hz] at hh
      · funext i
        have := Nf i
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact this.symm
    have ht : B 0 0 + B 1 1 + B 2 2 =
        A.det⁻¹ * (A.adjugate 0 0 + A.adjugate 1 1 + A.adjugate 2 2) := by
      simp only [hB]
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have ha : A.adjugate 0 0 + A.adjugate 1 1 + A.adjugate 2 2 = A.det := by
      rw [Matrix.det_fin_three] at hz ⊢
      rw [Matrix.adjugate_fin_three]
      simp [A, Matrix.sub_apply] at hz ⊢
      linear_combination hz + tr
    rw [ht, ha, inv_mul_cancel₀ hd]
  · have d := TiedData.delta_sum h i 1
    have fl (k : Fin 3) := e2 i k
    simp only [eq_comm (a := i)] at fl
    linear_combination -(B i 0 * Nf 0 + B i 1 * Nf 1 + B i 2 * Nf 2) +
      h 0 * fl 0 + h 1 * fl 1 + h 2 * fl 2 + d

namespace BothData

variable (D : BothData)

theorem conjY (i j : Fin 3) (x : ℂ) :
    conj (if i = j then x else 0) = if j = i then conj x else 0 := by
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- The mirror `(X, Y, A) -> (Y, X, -A - r)`. -/
noncomputable def mirror : BothData where
  c := D.c
  g := D.g
  f := D.h
  h := D.f
  M := D.N
  N := D.M
  Y := fun i j => -conj (D.Y j i) - if i = j then (D.r : ℂ) * D.c j else 0
  r := D.r
  P := D.Q
  Q := D.P
  c0 := D.c0
  c01 := D.c01
  c12 := D.c12
  g01 := D.g01
  g1 := D.g1
  g2 := D.g2
  r_pos := D.r_pos
  P_pos := D.Q_pos
  Q_pos := D.P_pos
  val := by linarith [D.val]
  Mh := D.Nh
  Nh := D.Mh
  trM := D.trN
  trN := D.trM
  hf := D.hh
  hh := D.hf
  Mf := D.Nf
  Nf := D.Mf
  eqX := by
    intro i j
    have e := congrArg conj (D.eqY j i)
    simp only [map_add, map_mul, map_neg, D.Nh, Complex.conj_conj, Complex.conj_ofReal, conjY] at e
    have d := TiedData.delta_sum (fun k => D.N k j) i (D.r * D.c i)
    have fl (k : Fin 3) : (if i = k then (D.r : ℂ) * D.c k else 0) =
        if k = i then (D.r : ℂ) * D.c i else 0 := by
      by_cases h : i = k
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    have fl2 : (if i = j then (D.c i : ℂ) * D.g i else 0) =
        if i = j then (D.c j : ℂ) * D.g j else 0 := by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [fl2] at e
    beta_reduce at d
    simp only [fl]
    linear_combination -e - d
  eqY := by
    intro i j
    have e := congrArg conj (D.eqX j i)
    simp only [map_add, map_sub, map_mul, map_neg, D.Mh, Complex.conj_conj, Complex.conj_ofReal,
      conjY] at e
    have d := TiedData.delta_sum (fun k => D.M i k) j (D.r * D.c j)
    have fl2 : (if i = j then (D.c i : ℂ) * D.g i else 0) =
        if i = j then (D.c j : ℂ) * D.g j else 0 := by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [fl2] at e
    beta_reduce at d
    linear_combination -e - d
  nodec := by
    intro i hi
    apply D.nodec i
    intro j hj
    obtain ⟨a, b, c, d⟩ := hi j hj
    simp only [if_neg hj, if_neg (Ne.symm hj), sub_zero, neg_eq_zero] at c d
    exact ⟨b, a, TiedData.conjz d, TiedData.conjz c⟩

theorem c1pos : 0 < D.c 1 := D.c0.trans_lt D.c01
theorem c2pos : 0 < D.c 2 := D.c1pos.trans D.c12
theorem g0pos : 0 < D.g 0 := D.g1.trans D.g01
theorem c1ne : (D.c 1 : ℂ) ≠ 0 := by exact_mod_cast D.c1pos.ne'
theorem c2ne : (D.c 2 : ℂ) ≠ 0 := by exact_mod_cast D.c2pos.ne'
theorem g0ne : (D.g 0 : ℂ) ≠ 0 := by exact_mod_cast D.g0pos.ne'
theorem g1ne : (D.g 1 : ℂ) ≠ 0 := by exact_mod_cast D.g1.ne'
theorem g2c : (D.g 2 : ℂ) = 0 := by rw [D.g2, Complex.ofReal_zero]
theorem valc : (D.P : ℂ) + D.Q - D.r = 2 * (D.g 0 + D.g 1) := by exact_mod_cast D.val
theorem csq_ne : (D.c 1 : ℂ) ^ 2 - (D.c 0 : ℂ) ^ 2 ≠ 0 := by
  have h : D.c 1 ^ 2 - D.c 0 ^ 2 ≠ 0 := by nlinarith [D.c0, D.c01]
  exact_mod_cast h

/-- First equation applied to `f`. -/
theorem Yf (i : Fin 3) : D.Y i 0 * D.f 0 + D.Y i 1 * D.f 1 + D.Y i 2 * D.f 2 =
    D.c i * (D.P - D.r - D.g i) * D.f i := by
  have d := TiedData.delta_sum D.f i (D.c i * D.g i)
  have fl (k : Fin 3) : (if i = k then (D.c k : ℂ) * D.g k else 0) =
      if k = i then (D.c i : ℂ) * D.g i else 0 := by
    by_cases h : i = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have e (k : Fin 3) := D.eqX i k
  simp only [fl] at e
  linear_combination -(D.Y i 0 * D.Mf 0 + D.Y i 1 * D.Mf 1 + D.Y i 2 * D.Mf 2) +
    D.f 0 * e 0 + D.f 1 * e 1 + D.f 2 * e 2 - D.c i * D.r * D.Mf i +
    D.c i * D.P * D.f i * D.hf - d

theorem hY (j : Fin 3) :
    conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j + conj (D.h 2) * D.Y 2 j =
      conj (D.h j) * D.c j * (D.g j - D.Q) := by
  have f (k : Fin 3) := congrArg conj (D.Nf k)
  simp only [map_add, map_mul, D.Nh] at f
  have d := TiedData.delta_sum (fun k => conj (D.h k)) j (D.c j * D.g j)
  beta_reduce at d
  linear_combination conj (D.h 0) * D.eqY 0 j + conj (D.h 1) * D.eqY 1 j +
    conj (D.h 2) * D.eqY 2 j - D.Y 0 j * f 0 - D.Y 1 j * f 1 - D.Y 2 j * f 2 + d -
    D.Q * conj (D.h j) * D.c j * D.hh

/-- (I). -/
theorem idI : D.g 1 * D.c 0 * (conj (D.h 0) * D.f 0) + D.g 0 * D.c 1 * (conj (D.h 1) * D.f 1) +
    (D.g 0 + D.g 1) * D.c 2 * (conj (D.h 2) * D.f 2) = 0 := by
  have g2 := D.g2c
  linear_combination (conj (D.h 0) * D.Yf 0 + conj (D.h 1) * D.Yf 1 + conj (D.h 2) * D.Yf 2 -
    D.f 0 * D.hY 0 - D.f 1 * D.hY 1 - D.f 2 * D.hY 2) * (-1 / 2 : ℂ) -
    (D.c 0 * conj (D.h 0) * D.f 0 + D.c 1 * conj (D.h 1) * D.f 1 +
      D.c 2 * conj (D.h 2) * D.f 2) / 2 * D.valc + D.c 2 * conj (D.h 2) * D.f 2 * g2

/-- Case 3(b): `M = f f*`. -/
theorem singularM (hM : ∀ i j, D.M i j = D.f i * conj (D.f j)) : False := by
  have key (i j : Fin 3) : (D.c i : ℂ) * D.g i * D.f i * conj (D.f j) =
      if i = j then (D.c j : ℂ) * D.g j else 0 := by
    have e := D.eqX i j
    simp only [hM] at e
    linear_combination conj (D.f j) * D.Yf i - e
  have k11 := key 1 1
  rw [if_pos rfl] at k11
  have n11 := D.c1ne
  have hcg := mul_ne_zero D.c1ne D.g1ne
  have hne : (D.c 1 : ℂ) * D.g 1 * D.f 1 * conj (D.f 1) ≠ 0 := by rw [k11]; exact hcg
  have f1b := right_ne_zero_of_mul hne
  have f1' := left_ne_zero_of_mul hne
  have f1 := right_ne_zero_of_mul f1'
  have fb (j : Fin 3) (hj : j ≠ 1) : conj (D.f j) = 0 := by
    have k := key 1 j
    rw [if_neg (Ne.symm hj)] at k
    exact (mul_eq_zero.mp k).resolve_left f1'
  have f0 := TiedData.conjz (fb 0 (by decide))
  have f2 := TiedData.conjz (fb 2 (by decide))
  have c0 : (D.c 0 : ℂ) = 0 := by
    have k := key 0 0
    rw [if_pos rfl, f0, mul_zero, zero_mul] at k
    exact (mul_eq_zero.mp k.symm).resolve_right D.g0ne
  have h1 : conj (D.h 1) = 0 := by
    have i := D.idI
    rw [f0, f2] at i
    apply (mul_eq_zero.mp (_ : _ * (D.g 0 * D.c 1 * D.f 1) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero D.g0ne D.c1ne) f1)
    linear_combination i
  have Yc (i : Fin 3) (hi : i ≠ 1) : D.Y i 1 = 0 := by
    have y := D.Yf i
    have fi : D.f i = 0 := TiedData.conjz (fb i hi)
    rw [f0, f2, fi] at y
    simp only [mul_zero, zero_add, add_zero] at y
    exact (mul_eq_zero.mp y).resolve_right f1
  have e1 (i : Fin 3) : D.N i 1 * D.Y 1 1 = if i = 1 then (D.c 1 : ℂ) * D.g 1 else 0 := by
    have e := D.eqY i 1
    rw [Yc 0 (by decide), Yc 2 (by decide), h1] at e
    linear_combination e
  have e11 := e1 1
  rw [if_pos rfl] at e11
  have hne2 : D.N 1 1 * D.Y 1 1 ≠ 0 := by rw [e11]; exact hcg
  have N1 (i : Fin 3) (hi : i ≠ 1) : D.N 1 i = 0 := by
    have e := e1 i
    rw [if_neg hi] at e
    rw [← D.Nh i 1, (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul hne2), map_zero]
  apply D.nodec 1
  intro j hj
  refine ⟨by rw [fb j hj, mul_zero], by rw [TiedData.conjz h1, zero_mul], ?_, Yc j hj⟩
  have e := D.eqY 1 j
  rw [if_neg (Ne.symm hj), N1 0 (by decide), N1 2 (by decide), TiedData.conjz h1] at e
  apply (mul_eq_zero.mp (_ : D.N 1 1 * _ = 0)).resolve_left (left_ne_zero_of_mul hne2)
  linear_combination e

end BothData
end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreBothA

section -- RitzK3.CoreBothB

/- Step 16a with invertible multipliers: relation (5), cases 1, 2 and 3(a). -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- `BothData` with `U = M⁻¹`, `V = N⁻¹`, through `T = C (H - G U) = (K + V G) C`. -/
structure RegData extends BothData where
  U : Fin 3 → Fin 3 → ℂ
  V : Fin 3 → Fin 3 → ℂ
  Uh : ∀ i j, conj (U i j) = U j i
  Vh : ∀ i j, conj (V i j) = V j i
  trU : U 0 0 + U 1 1 + U 2 2 = 1
  trV : V 0 0 + V 1 1 + V 2 2 = 1
  Uf : ∀ i, U i 0 * f 0 + U i 1 * f 1 + U i 2 * f 2 = f i
  Vf : ∀ i, V i 0 * h 0 + V i 1 * h 1 + V i 2 * h 2 = h i
  Y1 : ∀ i j, Y i j = c i * (P * f i * conj (f j) - g i * U i j) -
    if i = j then (r : ℂ) * c j else 0
  Y2 : ∀ i j, Y i j = c j * (-(Q : ℂ) * h i * conj (h j) + g j * V i j)

theorem both_reg (D : BothData) (hM : ¬ ∀ i j, D.M i j = D.f i * conj (D.f j))
    (hN : ¬ ∀ i j, D.N i j = D.h i * conj (D.h j)) : ∃ R : RegData, R.toBothData = D := by
  obtain ⟨U, Uh, trU, Uf, MU, -⟩ :=
    (both_inverse D.M D.f D.Mh D.trM D.hf D.Mf).resolve_left hM
  obtain ⟨V, Vh, trV, Vf, -, VN⟩ :=
    (both_inverse D.N D.h D.Nh D.trN D.hh D.Nf).resolve_left hN
  refine ⟨{ D with
    U := U, V := V, Uh := Uh, Vh := Vh, trU := trU, trV := trV, Uf := Uf, Vf := Vf
    Y1 := ?_, Y2 := ?_ }, rfl⟩
  · intro i j
    have d1 := TiedData.delta_sum (fun k => D.Y i k) j 1
    have d2 := TiedData.delta_sum (fun k => U k j) i (D.c i * D.g i)
    beta_reduce at d1 d2
    have fl (k : Fin 3) : (if i = k then (D.c k : ℂ) * D.g k else 0) =
        if k = i then (D.c i : ℂ) * D.g i else 0 := by
      by_cases h : i = k
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    have fr : (if i = j then (D.r : ℂ) * D.c j else 0) = D.r * D.c i * if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    have e (k : Fin 3) := D.eqX i k
    simp only [fl] at e
    have uf := congrArg conj (Uf j)
    simp only [map_add, map_mul, Uh] at uf
    rw [fr]
    linear_combination U 0 j * e 0 + U 1 j * e 1 + U 2 j * e 2 - D.Y i 0 * MU 0 j -
      D.Y i 1 * MU 1 j - D.Y i 2 * MU 2 j - d1 - d2 - D.r * D.c i * MU i j +
      D.c i * D.P * D.f i * uf
  · intro i j
    have d1 := TiedData.delta_sum (fun k => D.Y k j) i 1
    have d2 := TiedData.delta_sum (fun k => V i k) j (D.c j * D.g j)
    beta_reduce at d1 d2
    have vn (k : Fin 3) := VN i k
    simp only [eq_comm (a := i)] at vn
    linear_combination V i 0 * D.eqY 0 j + V i 1 * D.eqY 1 j + V i 2 * D.eqY 2 j -
      D.Y 0 j * vn 0 - D.Y 1 j * vn 1 - D.Y 2 j * vn 2 - d1 + d2 -
      D.Q * conj (D.h j) * D.c j * Vf i

namespace RegData

variable (D : RegData)

noncomputable def mirror : RegData where
  toBothData := D.toBothData.mirror
  U := D.V
  V := D.U
  Uh := D.Vh
  Vh := D.Uh
  trU := D.trV
  trV := D.trU
  Uf := D.Vf
  Vf := D.Uf
  Y1 := by
    intro i j
    change -conj (D.Y j i) - (if i = j then (D.r : ℂ) * D.c j else 0) =
      D.c i * (D.Q * D.h i * conj (D.h j) - D.g i * D.V i j) -
        if i = j then (D.r : ℂ) * D.c j else 0
    rw [D.Y2 j i]
    simp only [map_add, map_mul, map_neg, D.Vh, Complex.conj_conj, Complex.conj_ofReal]
    ring
  Y2 := by
    intro i j
    change -conj (D.Y j i) - (if i = j then (D.r : ℂ) * D.c j else 0) =
      D.c j * (-(D.P : ℂ) * D.f i * conj (D.f j) + D.g j * D.U i j)
    have fr : (if i = j then (D.r : ℂ) * D.c i else 0) =
        if i = j then (D.r : ℂ) * D.c j else 0 := by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [D.Y1 j i]
    simp only [map_sub, map_mul, D.Uh, Complex.conj_conj, Complex.conj_ofReal, BothData.conjY, fr]
    ring

/-- (5), off the diagonal. -/
theorem rel {i j : Fin 3} (hij : i ≠ j) : D.c i * D.g i * D.U i j + D.c j * D.g j * D.V i j =
    D.P * D.c i * D.f i * conj (D.f j) + D.Q * D.c j * D.h i * conj (D.h j) := by
  have a := D.Y1 i j
  rw [if_neg hij] at a
  linear_combination a - D.Y2 i j

theorem rel' {i j : Fin 3} (hij : i ≠ j) : D.c j * D.g j * D.U i j + D.c i * D.g i * D.V i j =
    D.P * D.c j * D.f i * conj (D.f j) + D.Q * D.c i * D.h i * conj (D.h j) := by
  have a := congrArg conj (D.rel (Ne.symm hij))
  simp only [map_add, map_mul, D.Uh, D.Vh, Complex.conj_conj, Complex.conj_ofReal] at a
  linear_combination a

theorem relD (i : Fin 3) (hc : (D.c i : ℂ) ≠ 0) : D.g i * (D.U i i + D.V i i) =
    D.P * (conj (D.f i) * D.f i) + D.Q * (conj (D.h i) * D.h i) - D.r := by
  have a := D.Y1 i i
  rw [if_pos rfl] at a
  apply mul_left_cancel₀ hc
  linear_combination a - D.Y2 i i

theorem E2 : D.P * (conj (D.f 2) * D.f 2) + D.Q * (conj (D.h 2) * D.h 2) = D.r := by
  have a := D.relD 2 D.c2ne
  rw [D.g2c] at a
  linear_combination -a

theorem Pne : (D.P : ℂ) ≠ 0 := by exact_mod_cast D.P_pos.ne'
theorem Qne : (D.Q : ℂ) ≠ 0 := by exact_mod_cast D.Q_pos.ne'
theorem rne : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'

/-- `f` a coordinate vector `e_i` and `h_i = 0`: plane `i` decouples. -/
theorem single (i : Fin 3) (hz : ∀ j, j ≠ i → D.f j = 0) (hi : D.h i = 0) : False := by
  have hsum (y : Fin 3 → ℂ) : y 0 * D.f 0 + y 1 * D.f 1 + y 2 * D.f 2 = y i * D.f i := by
    have : ∑ j, y j * D.f j = y i * D.f i :=
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero])
        (fun h => (h (Finset.mem_univ i)).elim)
    rwa [Fin.sum_univ_three] at this
  have fi : D.f i ≠ 0 := by
    intro h0
    have := (hsum (fun j => conj (D.f j))).symm.trans D.hf
    simp [h0] at this
  apply D.nodec i
  intro j hj
  have u : D.U j i = 0 := by
    have := (hsum (D.U j)).symm.trans (D.Uf j)
    rw [hz j hj] at this
    exact (mul_eq_zero.mp this).resolve_right fi
  have u' : D.U i j = 0 := by rw [← D.Uh j i, u, map_zero]
  refine ⟨by rw [hz j hj, map_zero, mul_zero], by rw [hi, zero_mul], ?_, ?_⟩
  · rw [D.Y1, if_neg (Ne.symm hj), u', hz j hj, map_zero]; ring
  · rw [D.Y1, if_neg hj, u, hz j hj]; ring

/-- `f_2 = 0` and `f`, `h` with disjoint supports. -/
theorem disjoint (f2 : D.f 2 = 0) (w0 : conj (D.h 0) * D.f 0 = 0)
    (w1 : conj (D.h 1) * D.f 1 = 0) : False := by
  by_cases f0 : D.f 0 = 0
  · by_cases f1 : D.f 1 = 0
    · simpa [f0, f1, f2] using D.hf
    · refine D.single 1 ?_ (TiedData.conjz ((mul_eq_zero.mp w1).resolve_right f1))
      intro j hj; fin_cases j; exacts [f0, (hj rfl).elim, f2]
  have h0 := TiedData.conjz ((mul_eq_zero.mp w0).resolve_right f0)
  by_cases f1 : D.f 1 = 0
  · refine D.single 0 ?_ h0
    intro j hj; fin_cases j; exacts [(hj rfl).elim, f1, f2]
  have h1 := TiedData.conjz ((mul_eq_zero.mp w1).resolve_right f1)
  apply D.nodec 2
  intro j hj
  have hz : D.h j = 0 := by fin_cases j; exacts [h0, h1, (hj rfl).elim]
  refine ⟨by rw [f2, zero_mul], by rw [hz, map_zero, mul_zero], ?_, ?_⟩
  · rw [D.Y1, if_neg (Ne.symm hj), f2, D.g2c]; ring
  · rw [D.Y2, hz, D.g2c]; ring

/-- Cases 2 and 3(a) with `f_2 = 0`. -/
theorem f2_zero (f2 : D.f 2 = 0) : False := by
  have i := D.idI
  rw [f2] at i
  have h2 : conj (D.h 2) ≠ 0 := by
    intro h
    have e := D.E2
    rw [f2, h] at e
    exact D.rne (by linear_combination -e)
  by_cases hc : (D.c 0 : ℂ) = 0
  · have e02 := D.rel' (by decide : (0 : Fin 3) ≠ 2)
    have e02' := D.rel (by decide : (0 : Fin 3) ≠ 2)
    have h0 : D.h 0 = 0 := by
      apply (mul_eq_zero.mp (_ : _ * (D.Q * D.c 2 * conj (D.h 2)) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero D.Qne D.c2ne) h2)
      rw [hc, D.g2c] at e02'
      linear_combination -e02'
    apply D.disjoint f2 (by rw [h0, map_zero, zero_mul])
    apply (mul_eq_zero.mp (_ : ((D.g 0 : ℂ) * D.c 1) * _ = 0)).resolve_left
      (mul_ne_zero D.g0ne D.c1ne)
    rw [hc] at i
    linear_combination i
  have u0 := D.rel (by decide : (0 : Fin 3) ≠ 2)
  have u1 := D.rel (by decide : (1 : Fin 3) ≠ 2)
  have c0 := congrArg conj u0
  have c1 := congrArg conj u1
  simp only [map_add, map_mul, D.Uh, D.Vh, Complex.conj_conj, Complex.conj_ofReal, D.g2c, f2, map_zero] at c0 c1
  have row := D.Uf 2
  rw [f2] at row
  have s : D.c 1 * D.g 1 * (conj (D.h 0) * D.f 0) + D.c 0 * D.g 0 * (conj (D.h 1) * D.f 1) = 0 := by
    apply (mul_eq_zero.mp (_ : (D.Q * D.c 2 * D.h 2) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero D.Qne D.c2ne) (fun h => h2 (by rw [h, map_zero])))
    linear_combination D.c 0 * D.c 1 * D.g 0 * D.g 1 * row - D.c 1 * D.g 1 * D.f 0 * c0 -
      D.c 0 * D.g 0 * D.f 1 * c1
  apply D.disjoint f2
  · apply (mul_eq_zero.mp (_ : (D.g 0 * D.g 1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero D.g0ne D.g1ne) D.csq_ne)
    linear_combination D.g 0 * D.c 1 * s - D.c 0 * D.g 0 * i
  · apply (mul_eq_zero.mp (_ : (D.g 0 * D.g 1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero D.g0ne D.g1ne) D.csq_ne)
    linear_combination D.g 1 * D.c 1 * i - D.g 1 * D.c 0 * s

/-- Case 3(a) with `f_2 h_2 ≠ 0`. -/
theorem c0_zero (hc : (D.c 0 : ℂ) = 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0) : False := by
  have a := D.rel (by decide : (0 : Fin 3) ≠ 2)
  have b := D.rel' (by decide : (0 : Fin 3) ≠ 2)
  rw [hc, D.g2c] at a b
  have h0 : D.h 0 = 0 := by
    apply (mul_eq_zero.mp (_ : _ * (D.Q * D.c 2 * conj (D.h 2)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero D.Qne D.c2ne) ((map_ne_zero (starRingEnd ℂ)).mpr h2))
    linear_combination -a
  have f0 : D.f 0 = 0 := by
    apply (mul_eq_zero.mp (_ : _ * (D.P * D.c 2 * conj (D.f 2)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero D.Pne D.c2ne) ((map_ne_zero (starRingEnd ℂ)).mpr f2))
    linear_combination -b
  apply D.nodec 0
  intro j hj
  refine ⟨by rw [f0, zero_mul], by rw [h0, zero_mul], ?_, ?_⟩
  · rw [D.Y1, if_neg (Ne.symm hj), hc]; ring
  · rw [D.Y2, hc]; ring

/-- The (I)-(II) pair, solved: `h_i* f_i` is a real multiple of `h_2* f_2`. -/
theorem idII (hc : (D.c 0 : ℂ) ≠ 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0) :
    D.c 2 * (D.c 1 * D.g 1 * (conj (D.h 0) * D.f 0) + D.c 0 * D.g 0 * (conj (D.h 1) * D.f 1)) +
      D.c 0 * D.c 1 * (D.g 0 + D.g 1) * (conj (D.h 2) * D.f 2) = 0 := by
  have F2 := (map_ne_zero (starRingEnd ℂ)).mpr f2
  have H2 := (map_ne_zero (starRingEnd ℂ)).mpr h2
  have u0 := congrArg conj (D.rel (by decide : (0 : Fin 3) ≠ 2))
  have u1 := congrArg conj (D.rel (by decide : (1 : Fin 3) ≠ 2))
  have v0 := congrArg conj (D.rel' (by decide : (0 : Fin 3) ≠ 2))
  have v1 := congrArg conj (D.rel' (by decide : (1 : Fin 3) ≠ 2))
  simp only [map_add, map_mul, D.Uh, D.Vh, Complex.conj_conj, Complex.conj_ofReal, D.g2c, map_zero] at u0 u1 v0 v1
  set A := D.c 1 * D.g 1 * (conj (D.h 0) * D.f 0) + D.c 0 * D.g 0 * (conj (D.h 1) * D.f 1) with hA
  set A' := D.c 1 * D.g 1 * (D.h 0 * conj (D.f 0)) + D.c 0 * D.g 0 * (D.h 1 * conj (D.f 1)) with hA'
  have a1 : D.U 2 2 * (conj (D.f 2) * D.f 2) * (D.c 0 * D.c 1 * D.g 0 * D.g 1) +
      D.P * (conj (D.f 2) * D.f 2) * D.c 0 * D.c 1 * (conj (D.f 0) * D.f 0 * D.g 1 +
        conj (D.f 1) * D.f 1 * D.g 0) + D.Q * D.c 2 * (D.h 2 * conj (D.f 2)) * A =
      conj (D.f 2) * D.f 2 * (D.c 0 * D.c 1 * D.g 0 * D.g 1) := by
    rw [hA]
    linear_combination conj (D.f 2) * D.c 0 * D.c 1 * D.g 0 * D.g 1 * D.Uf 2 -
      conj (D.f 2) * D.f 0 * D.c 1 * D.g 1 * u0 - conj (D.f 2) * D.f 1 * D.c 0 * D.g 0 * u1
  have a2 : D.V 2 2 * (conj (D.h 2) * D.h 2) * (D.c 0 * D.c 1 * D.g 0 * D.g 1) +
      D.Q * (conj (D.h 2) * D.h 2) * D.c 0 * D.c 1 * (conj (D.h 0) * D.h 0 * D.g 1 +
        conj (D.h 1) * D.h 1 * D.g 0) + D.P * D.c 2 * (conj (D.h 2) * D.f 2) * A' =
      conj (D.h 2) * D.h 2 * (D.c 0 * D.c 1 * D.g 0 * D.g 1) := by
    rw [hA']
    linear_combination conj (D.h 2) * D.c 0 * D.c 1 * D.g 0 * D.g 1 * D.Vf 2 -
      conj (D.h 2) * D.h 0 * D.c 1 * D.g 1 * v0 - conj (D.h 2) * D.h 1 * D.c 0 * D.g 0 * v1
  have ca : conj A = A' := by
    simp only [hA, hA', map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have a1' := congrArg conj a1
  simp only [map_add, map_mul, D.Uh, Complex.conj_conj, Complex.conj_ofReal, ca] at a1'
  have hr : (D.h 2 * conj (D.f 2)) * A = (conj (D.h 2) * D.f 2) * A' := by
    apply mul_left_cancel₀ (mul_ne_zero D.Qne D.c2ne)
    linear_combination a1 - a1'
  have d0 := D.relD 0 hc
  have d1 := D.relD 1 D.c1ne
  apply (mul_eq_zero.mp (_ : (D.r * (D.h 2 * conj (D.f 2))) * _ = 0)).resolve_left
    (mul_ne_zero D.rne (mul_ne_zero h2 F2))
  linear_combination (conj (D.h 2) * D.h 2) * a1 + (conj (D.f 2) * D.f 2) * a2 +
    D.P * D.c 2 * (conj (D.f 2) * D.f 2) * hr -
    (conj (D.f 2) * D.f 2 * conj (D.h 2) * D.h 2 * (D.c 0 * D.c 1 * D.g 0 * D.g 1)) *
      (D.trU + D.trV) +
    (conj (D.f 2) * D.f 2 * conj (D.h 2) * D.h 2 * D.c 0 * D.c 1) * (D.g 1 * d0 + D.g 0 * d1) -
    D.c 2 * (D.h 2 * conj (D.f 2)) * A * D.E2

/-- Rows `i` of `U f = f` and `V h = h`, combined; `l_i`, `l_j` are the real ratios. -/
theorem rowEq (i j : Fin 3) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) (hc : (D.c i : ℂ) ≠ 0)
    (li lj : ℝ) (hl : (li : ℂ) ≠ 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0)
    (wi : conj (D.h i) * D.f i = li * (conj (D.h 2) * D.f 2))
    (wj : conj (D.h j) * D.f j = lj * (conj (D.h 2) * D.f 2)) :
    (((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) * (D.c i * li + D.c 2) +
        D.c i * D.g i * (D.c i * D.c j * (D.g i - D.g j)) * lj) *
        (D.P * (conj (D.f i) * D.f i) + D.Q * (conj (D.h i) * D.h i)) +
      D.c i * D.g i * li * (D.c i ^ 2 * D.g i - D.c j ^ 2 * D.g j) *
        (D.P * (conj (D.f j) * D.f j) + D.Q * (conj (D.h j) * D.h j)) =
      2 * D.c i * D.g i * li * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) := by
  have ne : i ≠ j := by rcases hij with h | h <;> rw [h.1, h.2] <;> decide
  have i2 : i ≠ 2 := by rcases hij with h | h <;> rw [h.1] <;> decide
  have F2 := (map_ne_zero (starRingEnd ℂ)).mpr f2
  have H2 := (map_ne_zero (starRingEnd ℂ)).mpr h2
  have ru : D.U i i * D.f i + D.U i j * D.f j + D.U i 2 * D.f 2 = D.f i := by
    have := D.Uf i
    rcases hij with h | h <;> rw [h.1] at this ⊢ <;> rw [h.2] <;> linear_combination this
  have rv : D.V i i * D.h i + D.V i j * D.h j + D.V i 2 * D.h 2 = D.h i := by
    have := D.Vf i
    rcases hij with h | h <;> rw [h.1] at this ⊢ <;> rw [h.2] <;> linear_combination this
  have r1 := D.rel ne
  have r2 := D.rel' ne
  have u2 := D.rel i2
  have v2 := D.rel' i2
  rw [D.g2c] at u2 v2
  have dg := D.relD i hc
  have cwi := congrArg conj wi
  have cwj := congrArg conj wj
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at cwi cwj
  have X : (D.c i * D.g i * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2)) *
        (2 * ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i)))) =
      ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) * D.c i *
        ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i))) *
        (D.P * (conj (D.f i) * D.f i) + D.Q * (conj (D.h i) * D.h i)) +
      D.c i * D.g i * ((D.c i ^ 2 * D.g i - D.c j ^ 2 * D.g j) *
          ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i))) *
          (D.P * (conj (D.f j) * D.f j) + D.Q * (conj (D.h j) * D.h j)) +
        (D.c i * D.c j * (D.g i - D.g j)) *
          (D.P * (conj (D.f i) * D.f i) * ((conj (D.h i) * D.f i) * (D.h j * conj (D.f j))) +
           D.Q * (conj (D.h i) * D.h i) * ((D.h i * conj (D.f i)) * (conj (D.h j) * D.f j)))) +
      ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) * D.c 2 *
        (D.Q * (conj (D.h i) * D.h i) * ((D.h i * conj (D.f i)) * (conj (D.h 2) * D.f 2)) +
         D.P * (conj (D.f i) * D.f i) * ((conj (D.h i) * D.f i) * (D.h 2 * conj (D.f 2)))) := by
    linear_combination
      -(D.c i * D.g i * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2)) *
        (conj (D.f i) * (conj (D.h i) * D.h i) * ru + conj (D.h i) * (conj (D.f i) * D.f i) * rv) +
      (D.c i * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2)) *
        ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i))) * (dg + D.E2) +
      D.c i * D.g i * (D.f j * conj (D.f i) * (conj (D.h i) * D.h i)) *
        (D.c i * D.g i * r1 - D.c j * D.g j * r2) +
      D.c i * D.g i * (D.h j * conj (D.h i) * (conj (D.f i) * D.f i)) *
        (D.c i * D.g i * r2 - D.c j * D.g j * r1) +
      ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) *
        (conj (D.f i) * (conj (D.h i) * D.h i) * D.f 2 * u2 +
         conj (D.h i) * (conj (D.f i) * D.f i) * D.h 2 * v2)
  rw [wi, wj, cwi, cwj] at X
  apply mul_left_cancel₀ (mul_ne_zero hl (mul_ne_zero (mul_ne_zero H2 f2) (mul_ne_zero h2 F2)))
  linear_combination -X

/-- The real contradiction at the end of case 1. -/
theorem final_real (c0 c1 c2 g0 g1 l0 l1 E0 E1 : ℝ) (hc0 : 0 < c0) (h01 : c0 < c1)
    (hg1 : 0 < g1) (hg0 : 0 < g0) (h0 : 0 < l0) (h1 : l1 < 0) (e0 : 0 ≤ E0) (e1 : 0 ≤ E1)
    (hE : E0 + E1 = 2 * (g0 + g1))
    (A : ((c0 ^ 2 * g0 ^ 2 - c1 ^ 2 * g1 ^ 2) * (c0 * l0 + c2) +
        c0 * g0 * (c0 * c1 * (g0 - g1)) * l1) * E0 +
      c0 * g0 * l0 * (c0 ^ 2 * g0 - c1 ^ 2 * g1) * E1 =
      2 * c0 * g0 * l0 * (c0 ^ 2 * g0 ^ 2 - c1 ^ 2 * g1 ^ 2))
    (B : ((c1 ^ 2 * g1 ^ 2 - c0 ^ 2 * g0 ^ 2) * (c1 * l1 + c2) +
        c1 * g1 * (c1 * c0 * (g1 - g0)) * l0) * E1 +
      c1 * g1 * l1 * (c1 ^ 2 * g1 - c0 ^ 2 * g0) * E0 =
      2 * c1 * g1 * l1 * (c1 ^ 2 * g1 ^ 2 - c0 ^ 2 * g0 ^ 2)) : False := by
  have hc1 := hc0.trans h01
  have hd : 0 < c1 ^ 2 - c0 ^ 2 := by nlinarith
  set q := (c0 ^ 2 * g0 ^ 2 - c1 ^ 2 * g1 ^ 2) * (c0 * l0 + c2) +
    c0 * g0 * (c0 * c1 * (g0 - g1)) * l1 - (c0 ^ 2 * g0 - c1 ^ 2 * g1) * c0 * g0 * l0 with hq
  have A' : E0 * q = 2 * (c0 * g0 * l0 * (g0 * g1 * (c1 ^ 2 - c0 ^ 2))) := by
    rw [hq]
    linear_combination A - c0 * g0 * l0 * (c0 ^ 2 * g0 - c1 ^ 2 * g1) * hE
  have B' : E1 * q = 2 * (c1 * g1 * l1 * (g0 * g1 * (c1 ^ 2 - c0 ^ 2))) := by
    rw [hq]
    linear_combination -B - c1 * g1 * l1 * (c0 ^ 2 * g0 - c1 ^ 2 * g1) * hE
  have k : 0 < g0 * g1 * (c1 ^ 2 - c0 ^ 2) := by positivity
  have p0 : 0 < E0 * q := by rw [A']; positivity
  have qpos : 0 < q := by
    by_contra h
    have := mul_nonneg e0 (neg_nonneg.mpr (not_lt.mp h))
    linarith
  have p1 : 0 ≤ E1 * q := mul_nonneg e1 qpos.le
  have n1 : c1 * g1 * l1 * (g0 * g1 * (c1 ^ 2 - c0 ^ 2)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc1 hg1) h1) k
  linarith

/-- Case 1. -/
theorem case1 (hc : 0 < D.c 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0) : False := by
  have hcc : (D.c 0 : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have I := D.idI
  have II := D.idII hcc f2 h2
  have c1 := D.c1pos
  have c2 := D.c2pos
  have g0 := D.g0pos
  have g1 := D.g1
  have d1 : 0 < D.c 1 ^ 2 - D.c 0 ^ 2 := by nlinarith [D.c01]
  have d2 : 0 < D.c 2 ^ 2 - D.c 1 ^ 2 := by nlinarith [D.c12]
  let l0 := D.c 0 * (D.g 0 + D.g 1) * (D.c 2 ^ 2 - D.c 1 ^ 2) /
    (D.g 1 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2))
  let m1 := D.c 1 * (D.g 0 + D.g 1) * ((D.c 2 ^ 2 - D.c 1 ^ 2) + (D.c 1 ^ 2 - D.c 0 ^ 2)) /
    (D.g 0 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2))
  have p0 : 0 < l0 := by positivity
  have p1 : 0 < m1 := by positivity
  have e0 : l0 * (D.g 1 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2)) =
    D.c 0 * (D.g 0 + D.g 1) * (D.c 2 ^ 2 - D.c 1 ^ 2) := div_mul_cancel₀ _ (by positivity)
  have e1 : m1 * (D.g 0 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2)) =
    D.c 1 * (D.g 0 + D.g 1) * ((D.c 2 ^ 2 - D.c 1 ^ 2) + (D.c 1 ^ 2 - D.c 0 ^ 2)) :=
      div_mul_cancel₀ _ (by positivity)
  have e0c := congrArg (fun x : ℝ => (x : ℂ)) e0
  have e1c := congrArg (fun x : ℝ => (x : ℂ)) e1
  push_cast at e0c e1c
  have w0 : conj (D.h 0) * D.f 0 = (l0 : ℂ) * (conj (D.h 2) * D.f 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.g1ne D.c2ne) D.csq_ne)
    linear_combination D.c 1 * II - D.c 0 * D.c 2 * I - conj (D.h 2) * D.f 2 * e0c
  have w1 : conj (D.h 1) * D.f 1 = ((-m1 : ℝ) : ℂ) * (conj (D.h 2) * D.f 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.g0ne D.c2ne) D.csq_ne)
    push_cast
    linear_combination -D.c 0 * II + D.c 1 * D.c 2 * I + conj (D.h 2) * D.f 2 * e1c
  have A := D.rowEq 0 1 (Or.inl ⟨rfl, rfl⟩) hcc l0 (-m1) (by exact_mod_cast p0.ne') f2 h2 w0 w1
  have B := D.rowEq 1 0 (Or.inr ⟨rfl, rfl⟩) D.c1ne (-m1) l0
    (by exact_mod_cast (neg_neg_of_pos p1).ne) f2 h2 w1 w0
  have hE : D.P * (conj (D.f 0) * D.f 0) + D.Q * (conj (D.h 0) * D.h 0) +
      (D.P * (conj (D.f 1) * D.f 1) + D.Q * (conj (D.h 1) * D.h 1)) =
      2 * ((D.g 0 : ℂ) + D.g 1) := by
    linear_combination D.P * D.hf + D.Q * D.hh - D.E2 + D.valc
  simp only [← Complex.normSq_eq_conj_mul_self] at A B hE
  exact final_real (D.c 0) (D.c 1) (D.c 2) (D.g 0) (D.g 1) l0 (-m1)
    (D.P * Complex.normSq (D.f 0) + D.Q * Complex.normSq (D.h 0))
    (D.P * Complex.normSq (D.f 1) + D.Q * Complex.normSq (D.h 1))
    hc D.c01 g1 g0 p0 (neg_neg_of_pos p1)
    (add_nonneg (mul_nonneg D.P_pos.le (Complex.normSq_nonneg _))
      (mul_nonneg D.Q_pos.le (Complex.normSq_nonneg _)))
    (add_nonneg (mul_nonneg D.P_pos.le (Complex.normSq_nonneg _))
      (mul_nonneg D.Q_pos.le (Complex.normSq_nonneg _)))
    (by exact_mod_cast hE) (by exact_mod_cast A) (by exact_mod_cast B)

theorem impossible (D : RegData) : False := by
  by_cases f2 : D.f 2 = 0
  · exact D.f2_zero f2
  by_cases h2 : D.h 2 = 0
  · exact D.mirror.f2_zero h2
  rcases D.c0.eq_or_lt with hc | hc
  · exact D.c0_zero (by exact_mod_cast hc.symm) f2 h2
  · exact D.case1 hc f2 h2

end RegData

theorem BothData.impossible (D : BothData) : False := by
  by_cases hM : ∀ i j, D.M i j = D.f i * conj (D.f j)
  · exact D.singularM hM
  by_cases hN : ∀ i j, D.N i j = D.h i * conj (D.h j)
  · exact D.mirror.singularM hN
  obtain ⟨R, -⟩ := both_reg D hM hN
  exact R.impossible

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreBothB

section -- RitzK3.CoreTiedB

/- Step 15D: the right-angle case `c 0 = 0`. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

namespace TiedData

variable (D : TiedData)

theorem all0 {P : Fin 3 → Prop} (h1 : P 1) (h2 : P 2) : ∀ j, j ≠ 0 → P j := by
  intro j hj; fin_cases j; exacts [(hj rfl).elim, h1, h2]
theorem all1 {P : Fin 3 → Prop} (h0 : P 0) (h2 : P 2) : ∀ j, j ≠ 1 → P j := by
  intro j hj; fin_cases j; exacts [h0, (hj rfl).elim, h2]
theorem all2 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, j ≠ 2 → P j := by
  intro j hj; fin_cases j; exacts [h0, h1, (hj rfl).elim]

theorem fne : (D.g 1 : ℂ) * (D.c 1 : ℂ) ^ 2 ≠ 0 := mul_ne_zero D.g1ne (pow_ne_zero 2 D.c1ne)

theorem dH01 (hc : (D.c 0 : ℂ) = 0) : D.H 0 1 = -2 * D.a 0 * conj (D.a 1) * D.g 1 := by
  have s := D.sym (by decide : (0 : Fin 3) ≠ 1)
  rw [hc] at s
  apply mul_right_cancel₀ D.fne
  linear_combination s

theorem dH10 (hc : (D.c 0 : ℂ) = 0) : D.H 1 0 = -2 * D.a 1 * conj (D.a 0) * D.g 1 := by
  rw [← D.Hh 0 1, D.dH01 hc]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem dH12 : (D.c 1 : ℂ) * (D.H 1 2 + 2 * D.g 1 * D.a 1 * conj (D.a 2)) =
    D.q * D.h 1 * (D.c 2 * conj (D.h 2)) := by
  apply mul_left_cancel₀ D.c1ne
  linear_combination D.idE (by decide : (1 : Fin 3) ≠ 2)

/-- Column 0. -/
theorem dcol0 (hc : (D.c 0 : ℂ) = 0) (i : Fin 3) : D.H 2 0 * D.N i 2 = 0 := by
  have k := D.key i 0
  have hif : (if i = 0 then (D.c 0 : ℂ) * D.g 0 else 0) = 0 := by rw [hc]; simp
  rw [hif, D.Ydiag 0, D.Yoff (by decide : (1 : Fin 3) ≠ 0), D.Yoff (by decide : (2 : Fin 3) ≠ 0),
    D.dH10 hc, D.g2c, hc] at k
  apply mul_left_cancel₀ D.c2ne
  linear_combination k

/-- Column 2. -/
theorem dcol2 (hc : (D.c 0 : ℂ) = 0) (i : Fin 3) :
    D.N i 1 * (D.q * D.h 1 * conj (D.h 2)) + D.N i 2 * D.H 2 2 = D.q * D.h i * conj (D.h 2) := by
  have k := D.key i 2
  have hif : (if i = 2 then (D.c 2 : ℂ) * D.g 2 else 0) = 0 := by rw [D.g2c]; simp
  rw [hif, D.Ydiag 2, D.Yoff (by decide : (0 : Fin 3) ≠ 2), D.Yoff (by decide : (1 : Fin 3) ≠ 2),
    D.dH12, D.g2c, hc] at k
  apply mul_left_cancel₀ D.c2ne
  linear_combination k

/-- Fact (Z). -/
theorem factZ (hc : (D.c 0 : ℂ) = 0) (hq : D.q ≠ 0) (h0 : D.h 0 ≠ 0) : D.h 2 = 0 := by
  by_contra h2
  have hqc : (D.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h2' : conj (D.h 2) ≠ 0 := fun h => h2 (conjz h)
  have f (k : Fin 3) := congrArg conj (D.Nfix hq k)
  simp only [map_add, map_mul, D.Nh] at f
  have e : D.H 2 2 = D.q * (conj (D.h 0) * D.h 0 + conj (D.h 2) * D.h 2) := by
    apply mul_left_cancel₀ h2'
    linear_combination conj (D.h 0) * D.dcol2 hc 0 + conj (D.h 1) * D.dcol2 hc 1 +
      conj (D.h 2) * D.dcol2 hc 2 - (D.q * D.h 1 * conj (D.h 2)) * f 1 - D.H 2 2 * f 2
  have hu (i : Fin 3) : D.N i 2 * conj (D.h 0) - D.N i 0 * conj (D.h 2) = 0 := by
    apply (mul_eq_zero.mp (_ : (D.q * D.h 0) * _ = 0)).resolve_left (mul_ne_zero hqc h0)
    linear_combination D.dcol2 hc i - D.q * conj (D.h 2) * D.Nfix hq i - D.N i 2 * e
  exact h0 (D.idF hq ![-conj (D.h 2), 0, conj (D.h 0)]
    (by rintro ⟨a, -, -⟩; exact h2' (by simpa using a))
    (fun i => by simp; linear_combination hu i)).1

/-- Decoupling of plane 2 when `c 0 = 0`. -/
theorem dec2 (hc : (D.c 0 : ℂ) = 0) (H0 : D.H 2 0 = 0) (H1 : D.H 2 1 = 0)
    (K0 : (D.q : ℂ) * D.h 2 * conj (D.h 0) = 0) (K1 : (D.q : ℂ) * D.h 2 * conj (D.h 1) = 0)
    (A : D.a 1 * conj (D.a 2) = 0) : False := by
  apply D.nodec 2
  refine all2 ⟨H0, K0, ?_, ?_⟩ ⟨H1, K1, ?_, ?_⟩
  · rw [D.Yoff (by decide), H0, D.g2c]; ring
  · rw [D.Yoff (by decide), hc]; ring
  · rw [D.Yoff (by decide), H1, D.g2c]; ring
  · rw [D.Yoff (by decide), D.Hrev H1]; linear_combination 2 * D.c 1 * D.g 1 * A

theorem dH12z (h : (D.q : ℂ) * D.h 1 * conj (D.h 2) = 0) (A : D.a 1 * conj (D.a 2) = 0) :
    D.H 1 2 = 0 := by
  apply (mul_eq_zero.mp (_ : (D.c 1 : ℂ) * _ = 0)).resolve_left D.c1ne
  linear_combination D.dH12 + D.c 2 * h - 2 * D.c 1 * D.g 1 * A

/-- Diagonal entry 1. -/
theorem dH11 (hc : (D.c 0 : ℂ) = 0) (h1 : D.a 1 ≠ 0) :
    D.H 1 1 = -(D.r : ℂ) + 2 * D.g 1 * (1 - conj (D.a 1) * D.a 1) +
      D.q * (conj (D.h 1) * D.h 1) := by
  have ia : (D.q : ℂ) * (conj (D.h 1) * D.c 1 * D.a 1 + conj (D.h 2) * D.c 2 * D.a 2) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    · have := D.idA hq
      rw [hc] at this
      linear_combination D.q * this
  have row := D.Ha 1
  rw [D.dH10 hc] at row
  apply mul_right_cancel₀ (mul_ne_zero D.c1ne h1)
  linear_combination D.c 1 * row - D.a 2 * D.dH12 - D.h 1 * ia +
    2 * D.g 1 * D.a 1 * D.c 1 * D.ha

/-- `N e_2 = 0`. -/
theorem case15D_kill (hc : (D.c 0 : ℂ) = 0) (hN : ∀ i, D.N i 2 = 0) : False := by
  have main (a1 : D.a 1 = 0) (hh : (D.q : ℂ) * D.h 0 = 0 ∧ (D.q : ℂ) * D.h 2 = 0) : False := by
    have k0 := congrArg conj hh.1
    have k2 := congrArg conj hh.2
    simp only [map_mul, map_zero, Complex.conj_ofReal] at k0 k2
    refine D.dec 1 (all1 ?_ (D.dH12z ?_ ?_)) (all1 ?_ ?_) (fun j _ => by rw [a1, zero_mul])
    · rw [D.dH10 hc, a1]; ring
    · linear_combination D.h 1 * k2
    · rw [a1, zero_mul]
    · linear_combination D.h 1 * k0
    · linear_combination D.h 1 * k2
  by_cases hq : D.q = 0
  · by_cases a1 : D.a 1 = 0
    · exact main a1 (by simp [hq])
    have k := D.key 1 1
    rw [if_pos rfl, hN 1, D.Ydiag 1, D.dH11 hc a1, D.Yeq 0 1, hc, hq] at k
    have e : D.N 1 1 * ((D.g 1 : ℂ) - D.r) = D.g 1 := by
      apply mul_left_cancel₀ D.c1ne
      push_cast at k
      linear_combination k
    have hreal : ((D.N 1 1).re : ℂ) = D.N 1 1 := Complex.conj_eq_iff_re.mp (D.Nh 1 1)
    rw [← hreal] at e
    have e' : (D.N 1 1).re * (D.g 1 - D.r) = D.g 1 := by exact_mod_cast e
    have t := congrArg Complex.re D.trN
    rw [hN 2] at t
    simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at t
    have b0 := D.Ndiag 0
    have b1 := D.Ndiag 1
    have p1 := mul_nonneg (by linarith : 0 ≤ (D.N 1 1).re) D.r_pos.le
    have p2 := mul_nonneg (by linarith : 0 ≤ 1 - (D.N 1 1).re) D.g1.le
    have z : (D.N 1 1).re * D.r = 0 := by nlinarith
    have x0 := (mul_eq_zero.mp z).resolve_right D.r_pos.ne'
    rw [x0, zero_mul] at e'
    exact D.g1.ne e'
  · obtain ⟨h0, h2, -⟩ := D.idF hq ![0, 0, 1] (by simp) (fun i => by simp [hN i])
    have h1 : D.h 1 ≠ 0 := fun h1 => D.h_ne hq ⟨h0, h1, h2⟩
    have ia := D.idA hq
    rw [h0, h2] at ia
    simp only [map_zero, zero_mul, zero_add, add_zero] at ia
    exact main ((mul_eq_zero.mp ia).resolve_left
      (mul_ne_zero (fun h => h1 (conjz h)) D.c1ne)) (by simp [h0, h2])

/-- Some `a_i = 0`, with `H 2 0 = 0`. -/
theorem case15D_zero (hc : (D.c 0 : ℂ) = 0) (H20 : D.H 2 0 = 0)
    (hz : D.a 0 = 0 ∨ D.a 1 = 0 ∨ D.a 2 = 0) : False := by
  have H02 := D.Hrev H20
  have Z : (D.q : ℂ) * D.h 0 * conj (D.h 2) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    by_cases h0 : D.h 0 = 0
    · simp [h0]
    · simp [D.factZ hc hq h0]
  have Z' := congrArg conj Z
  simp only [map_mul, map_zero, Complex.conj_ofReal, Complex.conj_conj] at Z'
  have ia (hq : D.q ≠ 0) : conj (D.h 1) * D.c 1 * D.a 1 + conj (D.h 2) * D.c 2 * D.a 2 = 0 := by
    have := D.idA hq
    rw [hc] at this
    linear_combination this
  by_cases a0 : D.a 0 = 0
  · have H01 : D.H 0 1 = 0 := by rw [D.dH01 hc, a0]; ring
    by_cases K : (D.q : ℂ) * D.h 0 * conj (D.h 1) = 0
    · exact D.dec 0 (all0 H01 H02) (all0 K Z) (fun j _ => by rw [a0, zero_mul])
    have hq : D.q ≠ 0 := fun h => K (by simp [h])
    have h0 : D.h 0 ≠ 0 := fun h => K (by simp [h])
    have h1 : conj (D.h 1) ≠ 0 := fun h => K (by simp [h])
    have i := ia hq
    rw [D.factZ hc hq h0] at i
    simp only [map_zero, zero_mul, add_zero] at i
    exact D.single 2 D.c2ne (all2 a0 ((mul_eq_zero.mp i).resolve_left (mul_ne_zero h1 D.c1ne)))
  by_cases a1 : D.a 1 = 0
  · have A : D.a 1 * conj (D.a 2) = 0 := by rw [a1, zero_mul]
    by_cases a2 : D.a 2 = 0
    · by_cases K : (D.q : ℂ) * D.h 0 * conj (D.h 1) = 0
      · exact D.dec 0 (all0 (by rw [D.dH01 hc, a1, map_zero]; ring) H02) (all0 K Z)
          (all0 (by rw [a1, map_zero, mul_zero]) (by rw [a2, map_zero, mul_zero]))
      have hq : D.q ≠ 0 := fun h => K (by simp [h])
      have h0 : D.h 0 ≠ 0 := fun h => K (by simp [h])
      have h2 := D.factZ hc hq h0
      exact D.dec2 hc H20 (D.Hrev (D.dH12z (by simp [h2]) A)) (by simp [h2]) (by simp [h2]) A
    · have qh := D.qh_zero D.c2ne (fun hq => by simpa [a1] using ia hq) a2
      have qh' := congrArg conj qh
      simp only [map_mul, map_zero, Complex.conj_ofReal] at qh'
      exact D.dec2 hc H20 (D.Hrev (D.dH12z (by linear_combination D.h 1 * qh') A))
        (by rw [qh, zero_mul]) (by rw [qh, zero_mul]) A
  · have a2 : D.a 2 = 0 := by tauto
    have A : D.a 1 * conj (D.a 2) = 0 := by rw [a2, map_zero, mul_zero]
    have qh := D.qh_zero D.c1ne (fun hq => by simpa [a2] using ia hq) a1
    have qh' := congrArg conj qh
    simp only [map_mul, map_zero, Complex.conj_ofReal] at qh'
    exact D.dec2 hc H20 (D.Hrev (D.dH12z (by rw [qh, zero_mul]) A))
      (by linear_combination Z') (by linear_combination D.h 2 * qh') A

/-- All `a_i` nonzero. -/
theorem case15D_generic (hc : (D.c 0 : ℂ) = 0) (H20 : D.H 2 0 = 0) (m : Fin 3)
    (hm : D.N m 2 ≠ 0) (a0 : D.a 0 ≠ 0) (a1 : D.a 1 ≠ 0) (a2 : D.a 2 ≠ 0) : False := by
  have H02 := D.Hrev H20
  have H00 : D.H 0 0 = -(D.r : ℂ) + 2 * D.g 1 * (conj (D.a 1) * D.a 1) := by
    have row := D.Ha 0
    rw [D.dH01 hc, H02] at row
    apply mul_right_cancel₀ a0
    linear_combination row
  have H11 := D.dH11 hc a1
  have V : D.H 2 2 - D.q + D.q * (conj (D.h 1) * D.h 1) = 2 * D.g 0 := by
    linear_combination D.val - H00 - H11
  have c2 := D.dcol2 hc m
  by_cases hq : D.q = 0
  · simp only [hq, Complex.ofReal_zero, zero_mul, mul_zero, zero_add, sub_zero, add_zero] at c2 V
    rw [(mul_eq_zero.mp c2).resolve_left hm] at V
    exact D.g0ne (by linear_combination -V / 2)
  have ia := D.idA hq
  rw [hc] at ia
  by_cases h2 : D.h 2 = 0
  swap
  · have h0 : D.h 0 = 0 := by
      by_contra h0
      exact h2 (D.factZ hc hq h0)
    have nf := D.Nfix hq m
    have hn := D.hn hq
    rw [h0] at nf hn
    have e : D.H 2 2 - D.q * D.h 2 * conj (D.h 2) = 0 := by
      apply (mul_eq_zero.mp (_ : D.N m 2 * _ = 0)).resolve_left hm
      linear_combination c2 - D.q * conj (D.h 2) * nf
    exact D.g0ne (by linear_combination (e - V + D.q * hn) / 2)
  rw [h2] at c2 ia
  simp only [map_zero, mul_zero, zero_mul, zero_add, add_zero] at c2 ia
  have H22 := (mul_eq_zero.mp c2).resolve_left hm
  have h1 : D.h 1 = 0 :=
    conjz ((mul_eq_zero.mp ((mul_eq_zero.mp ia).resolve_right a1)).resolve_right D.c1ne)
  have H12 : D.H 1 2 = -2 * D.g 1 * D.a 1 * conj (D.a 2) := by
    have := D.dH12
    rw [h1] at this
    apply mul_left_cancel₀ D.c1ne
    linear_combination this
  have H21 : D.H 2 1 = -2 * D.g 1 * D.a 2 * conj (D.a 1) := by
    rw [← D.Hh 1 2, H12]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [h1, H22] at V
  simp only [mul_zero, add_zero, zero_sub] at V
  have V' : -D.q = 2 * D.g 0 := by exact_mod_cast V
  obtain ⟨l, w, hl, ⟨n, hn⟩, hw⟩ := D.low (by linarith [D.g0pos])
  set s := Complex.normSq (D.a 1) with hs
  have hsc : conj (D.a 1) * D.a 1 = (s : ℂ) := (Complex.normSq_eq_conj_mul_self).symm
  have hrc : (D.r : ℂ) = 2 * D.g 1 * s := by
    have row := D.Ha 2
    rw [H20, H21, H22] at row
    apply mul_right_cancel₀ a2
    linear_combination row + 2 * D.g 1 * D.a 2 * hsc
  have hr : D.r = 2 * D.g 1 * s := by exact_mod_cast hrc
  have hs1 : s ≤ 1 := by
    have e := D.ha
    simp only [← Complex.normSq_eq_conj_mul_self] at e
    have e' : Complex.normSq (D.a 0) + Complex.normSq (D.a 1) + Complex.normSq (D.a 2) = 1 := by
      exact_mod_cast e
    linarith [Complex.normSq_nonneg (D.a 0), Complex.normSq_nonneg (D.a 2)]
  have hl0 : l < 0 := by linarith [D.r_pos]
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  have H00' : D.H 0 0 = 0 := by rw [H00, hsc, hrc]; ring
  rw [H00', H02, D.dH01 hc] at w0
  rw [D.dH10 hc, H12, H11, h1, hsc] at w1
  rw [H20, H21, H22] at w2
  have hw1 : w 1 ≠ 0 := by
    intro h
    rw [h] at w0 w2
    have z0 : w 0 = 0 := by
      apply (mul_eq_zero.mp (_ : (l : ℂ) * w 0 = 0)).resolve_left hlc
      linear_combination -w0
    have z2 : w 2 = 0 := by
      apply (mul_eq_zero.mp (_ : (l : ℂ) * w 2 = 0)).resolve_left hlc
      linear_combination -w2
    fin_cases n
    exacts [hn z0, hn h, hn z2]
  have eq : ((l : ℂ) + 2 * D.g 1 * s) * (l - 2 * D.g 1 * (1 - s)) = 0 := by
    apply (mul_eq_zero.mp (_ : _ * w 1 = 0)).resolve_right hw1
    linear_combination -(l : ℂ) * w1 + 2 * D.g 1 * D.a 1 * conj (D.a 0) * w0 +
      2 * D.g 1 * D.a 1 * conj (D.a 2) * w2 - (l : ℂ) * w 1 * hrc +
      4 * D.g 1 ^ 2 * D.a 1 * conj (D.a 1) * w 1 * D.ha +
      (4 * D.g 1 ^ 2 * w 1 * (1 - s) - 4 * D.g 1 ^ 2 * w 1 * D.a 1 * conj (D.a 1)) * hsc
  have eq' : (l + 2 * D.g 1 * s) * (l - 2 * D.g 1 * (1 - s)) = 0 := by exact_mod_cast eq
  have p := mul_nonneg D.g1.le (by linarith : 0 ≤ 1 - s)
  rcases mul_eq_zero.mp eq' with h | h <;> linarith

/-- 15D. -/
theorem case15D (hc : D.c 0 = 0) : False := by
  have hc' : (D.c 0 : ℂ) = 0 := by exact_mod_cast hc
  by_cases hN : ∀ i, D.N i 2 = 0
  · exact D.case15D_kill hc' hN
  push_neg at hN
  obtain ⟨m, hm⟩ := hN
  have H20 := (mul_eq_zero.mp (D.dcol0 hc' m)).resolve_right hm
  by_cases a0 : D.a 0 = 0
  · exact D.case15D_zero hc' H20 (Or.inl a0)
  by_cases a1 : D.a 1 = 0
  · exact D.case15D_zero hc' H20 (Or.inr (Or.inl a1))
  by_cases a2 : D.a 2 = 0
  · exact D.case15D_zero hc' H20 (Or.inr (Or.inr a2))
  exact D.case15D_generic hc' H20 m hm a0 a1 a2

end TiedData
end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreTiedB

section -- RitzK3.CoreTiedC

/- Step 15A: `c 0 > 0`, `q ≠ 0`, all `a_i ≠ 0`. Everything is written in the phase-free
products `z_i = conj p_i a_i`, `Z_i = conj z_i`, `x_i = |a_i|^2`, `E_ij = conj a_i H_ij a_j`. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- Identity (Y). -/
theorem tied_poly_Y (q r g0 g1 z0 z1 Z0 Z1 x0 x1 C0 C1 H00 H11 H22 E E02 E12 n0 n1 n2 : ℂ)
    (dl : Z0 * z1 - z0 * Z1 = 0)
    (row0 : H00 * x0 + E + E02 + r * x0 = 0) (row1 : E + H11 * x1 + E12 + r * x1 = 0)
    (val : H00 + H11 + H22 + 2 * r - q - 2 * (g0 + g1) = 0)
    (f02 : C0 * E02 + 2 * g0 * C0 * x0 * (1 - x0 - x1) - q * Z0 * (-z0 - z1) = 0)
    (f12 : C1 * E12 + 2 * g1 * C1 * x1 * (1 - x0 - x1) - q * Z1 * (-z0 - z1) = 0)
    (h22 : H22 - q * n2 = 0) (nn : n0 + n1 + n2 - 1 = 0)
    (m0 : n0 * C0 * x0 - z0 * Z0 = 0) (m1 : n1 * C1 * x1 - z1 * Z1 = 0) :
    E * (x0 + x1) * C0 * C1 + 2 * (g0 + g1) * (x0 + x1) * x0 * x1 * C0 * C1 -
      q * Z0 * z1 * (x1 * C1 + x0 * C0) = 0 := by
  linear_combination (-1 : ℂ) * (C0 * C1 * x0 * x1 * val + (-C0 * C1 * x1) * row0 +
    (-C0 * C1 * x0) * row1 + (C1 * x1) * f02 + (C0 * x0) * f12 + (-C0 * C1 * x0 * x1) * h22 +
    (-C0 * C1 * q * x0 * x1) * nn + (C1 * q * x1) * m0 + (C0 * q * x0) * m1 +
    (C0 * q * x0) * dl)

/-- Identity (K). -/
theorem tied_poly_K (q r g0 g1 z0 z1 Z0 Z1 x0 x1 C0 C1 H00 H22 E E02 E20 E21 n0 n1 n2 : ℂ)
    (dl : Z0 * z1 - z0 * Z1 = 0)
    (row0 : H00 * x0 + E + E02 + r * x0 = 0)
    (row2 : E20 + E21 + H22 * (1 - x0 - x1) + r * (1 - x0 - x1) = 0)
    (Y : E * (x0 + x1) * C0 * C1 + 2 * (g0 + g1) * (x0 + x1) * x0 * x1 * C0 * C1 -
      q * Z0 * z1 * (x1 * C1 + x0 * C0) = 0)
    (f02 : C0 * E02 + 2 * g0 * C0 * x0 * (1 - x0 - x1) - q * Z0 * (-z0 - z1) = 0)
    (f20 : C0 * E20 + 2 * g0 * C0 * x0 * (1 - x0 - x1) - q * z0 * (-Z0 - Z1) = 0)
    (f21 : C1 * E21 + 2 * g1 * C1 * x1 * (1 - x0 - x1) - q * z1 * (-Z0 - Z1) = 0)
    (h22 : H22 - q * n2 = 0) (nn : n0 + n1 + n2 - 1 = 0)
    (m0 : n0 * C0 * x0 - z0 * Z0 = 0) (m1 : n1 * C1 * x1 - z1 * Z1 = 0)
    (RR : z0 * (H00 - g0 + 2 * g0 * x0) * x1 * (1 - x0 - x1) + z1 * E * (1 - x0 - x1) +
      2 * g1 * z1 * x0 * x1 * (1 - x0 - x1) + (-z0 - z1) * E20 * x1 -
      (q + g0) * z0 * x1 * (1 - x0 - x1) = 0) :
    q * z1 * Z0 * x0 * x1 * (C0 - C1) * (z0 + z1) = 0 := by
  linear_combination -C0 * C1 * x0 * (x0 + x1) * RR +
    (-C0*C1*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * row0 + (-C0*C1*x0*x1*z0*(x0 + x1)) * row2 +
    (-(x0*z1 - x1*z0)*(x0 + x1 - 1)) * Y + (C1*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * f02 +
    (-C1*x0*x1*z1*(x0 + x1)) * f20 + (C0*x0*x1*z0*(x0 + x1)) * f21 +
    (-C0*C1*x0*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * h22 +
    (-C0*C1*q*x0*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * nn +
    (C1*q*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * m0 + (C0*q*x0*z0*(x0 + x1)*(x0 + x1 - 1)) * m1 -
    (q*x0*z1*(x0 + x1)*(C0*x0 - C0 + C1*x1)) * dl

/-- (W): if `N h = h` and `tr N = 1`, then `N` is traceless modulo `h`. -/
theorem tied_det_W (N : Fin 3 → Fin 3 → ℂ) (h u v u' v' : Fin 3 → ℂ)
    (tr : N 0 0 + N 1 1 + N 2 2 = 1)
    (hh : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i)
    (hu : ∀ i, N i 0 * u 0 + N i 1 * u 1 + N i 2 * u 2 = u' i)
    (hv : ∀ i, N i 0 * v 0 + N i 1 * v 1 + N i 2 * v 2 = v' i) :
    (h 0 * (u' 1 * v 2 - u' 2 * v 1) - h 1 * (u' 0 * v 2 - u' 2 * v 0) +
      h 2 * (u' 0 * v 1 - u' 1 * v 0)) +
    (h 0 * (u 1 * v' 2 - u 2 * v' 1) - h 1 * (u 0 * v' 2 - u 2 * v' 0) +
      h 2 * (u 0 * v' 1 - u 1 * v' 0)) = 0 := by
  simp only [← hu, ← hv]
  linear_combination (h 0 * (u 1 * v 2 - u 2 * v 1) - h 1 * (u 0 * v 2 - u 2 * v 0) +
      h 2 * (u 0 * v 1 - u 1 * v 0)) * tr -
    (u 1 * v 2 - u 2 * v 1) * hh 0 + (u 0 * v 2 - u 2 * v 0) * hh 1 -
    (u 0 * v 1 - u 1 * v 0) * hh 2

namespace TiedData

variable (D : TiedData)

theorem case15A (hc : (D.c 0 : ℂ) ≠ 0) (hq : D.q ≠ 0) (ha : ∀ i, D.a i ≠ 0) : False := by
  have hqc : (D.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hA (i : Fin 3) : conj (D.a i) ≠ 0 := fun h => ha i (conjz h)
  have e02 := D.idE (by decide : (0 : Fin 3) ≠ 2)
  have e12 := D.idE (by decide : (1 : Fin 3) ≠ 2)
  have e20 := D.idE' (by decide : (0 : Fin 3) ≠ 2)
  have e21 := D.idE' (by decide : (1 : Fin 3) ≠ 2)
  -- H22
  have H22 : D.H 2 2 - D.q * (conj (D.h 2) * D.h 2) = 0 := by
    have hN : ¬ ∀ i, D.N i 2 = 0 := fun hN => hc (by
      exact_mod_cast (D.idF hq ![0, 0, 1] (by simp) (fun i => by simp [hN i])).2.2)
    push_neg at hN
    obtain ⟨m, hm⟩ := hN
    have k := D.key m 2
    have hif : (if m = 2 then (D.c 2 : ℂ) * D.g 2 else 0) = 0 := by rw [D.g2c]; simp
    have y0 : D.Y 0 2 = D.q * D.h 0 * (D.c 2 * conj (D.h 2)) := by
      rw [D.Yoff (by decide)]
      apply mul_left_cancel₀ hc
      linear_combination e02
    have y1 : D.Y 1 2 = D.q * D.h 1 * (D.c 2 * conj (D.h 2)) := by
      rw [D.Yoff (by decide)]
      apply mul_left_cancel₀ D.c1ne
      linear_combination e12
    rw [hif, y0, y1, D.Ydiag 2, D.g2c] at k
    apply (mul_eq_zero.mp (_ : (D.N m 2 * D.c 2) * _ = 0)).resolve_left (mul_ne_zero hm D.c2ne)
    linear_combination k - D.q * (D.c 2 * conj (D.h 2)) * D.Nfix hq m
  have hx2 : conj (D.a 2) * D.a 2 = 1 - conj (D.a 0) * D.a 0 - conj (D.a 1) * D.a 1 := by
    linear_combination D.ha
  have hz2 : conj (D.h 2) * D.c 2 * D.a 2 =
      -(conj (D.h 0) * D.c 0 * D.a 0) - conj (D.h 1) * D.c 1 * D.a 1 := by
    linear_combination D.idA hq
  have hZ2 : D.h 2 * D.c 2 * conj (D.a 2) =
      -(D.h 0 * D.c 0 * conj (D.a 0)) - D.h 1 * D.c 1 * conj (D.a 1) := by
    have := congrArg conj hz2
    simpa only [map_sub, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal] using this
  set z0 := conj (D.h 0) * D.c 0 * D.a 0 with dz0
  set z1 := conj (D.h 1) * D.c 1 * D.a 1 with dz1
  set Z0 := D.h 0 * D.c 0 * conj (D.a 0) with dZ0
  set Z1 := D.h 1 * D.c 1 * conj (D.a 1) with dZ1
  set x0 := conj (D.a 0) * D.a 0 with dx0
  set x1 := conj (D.a 1) * D.a 1 with dx1
  have x0ne : x0 ≠ 0 := mul_ne_zero (hA 0) (ha 0)
  have x1ne : x1 ≠ 0 := mul_ne_zero (hA 1) (ha 1)
  have xsum : x0 + x1 ≠ 0 := by
    have h : 0 < Complex.normSq (D.a 0) + Complex.normSq (D.a 1) :=
      add_pos (Complex.normSq_pos.mpr (ha 0)) (Complex.normSq_pos.mpr (ha 1))
    rw [dx0, dx1, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h.ne'
  have C0ne := pow_ne_zero 2 hc
  have C1ne := pow_ne_zero 2 D.c1ne
  let E (i j : Fin 3) := conj (D.a i) * D.H i j * D.a j
  have f02 : (D.c 0 : ℂ) ^ 2 * E 0 2 + 2 * D.g 0 * D.c 0 ^ 2 * x0 * (1 - x0 - x1) -
      D.q * Z0 * (-z0 - z1) = 0 := by
    rw [← hx2, ← hz2]; linear_combination conj (D.a 0) * D.a 2 * e02
  have f20 : (D.c 0 : ℂ) ^ 2 * E 2 0 + 2 * D.g 0 * D.c 0 ^ 2 * x0 * (1 - x0 - x1) -
      D.q * z0 * (-Z0 - Z1) = 0 := by
    rw [← hx2, ← hZ2]; linear_combination conj (D.a 2) * D.a 0 * e20
  have f12 : (D.c 1 : ℂ) ^ 2 * E 1 2 + 2 * D.g 1 * D.c 1 ^ 2 * x1 * (1 - x0 - x1) -
      D.q * Z1 * (-z0 - z1) = 0 := by
    rw [← hx2, ← hz2]; linear_combination conj (D.a 1) * D.a 2 * e12
  have f21 : (D.c 1 : ℂ) ^ 2 * E 2 1 + 2 * D.g 1 * D.c 1 ^ 2 * x1 * (1 - x0 - x1) -
      D.q * z1 * (-Z0 - Z1) = 0 := by
    rw [← hx2, ← hZ2]; linear_combination conj (D.a 2) * D.a 1 * e21
  have row0 : D.H 0 0 * x0 + E 0 1 + E 0 2 + D.r * x0 = 0 := by
    linear_combination conj (D.a 0) * D.Ha 0
  have row1 : E 1 0 + D.H 1 1 * x1 + E 1 2 + D.r * x1 = 0 := by
    linear_combination conj (D.a 1) * D.Ha 1
  have row2 : E 2 0 + E 2 1 + D.H 2 2 * (1 - x0 - x1) + D.r * (1 - x0 - x1) = 0 := by
    rw [← hx2]; linear_combination conj (D.a 2) * D.Ha 2
  have cH (i : Fin 3) := congrArg conj (D.Ha i)
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, D.Hh] at cH
  have row0' : D.H 0 0 * x0 + E 1 0 + E 2 0 + D.r * x0 = 0 := by
    linear_combination D.a 0 * cH 0
  have row2' : E 0 2 + E 1 2 + D.H 2 2 * (1 - x0 - x1) + D.r * (1 - x0 - x1) = 0 := by
    rw [← hx2]; linear_combination D.a 2 * cH 2
  have dl : Z0 * z1 - z0 * Z1 = 0 := by
    apply (mul_eq_zero.mp (_ : (D.q * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero hqc D.csq_ne)
    linear_combination (D.c 0 : ℂ) ^ 2 * D.c 1 ^ 2 * (row2 - row2') -
      (D.c 1 : ℂ) ^ 2 * (f20 - f02) - (D.c 0 : ℂ) ^ 2 * (f21 - f12)
  have hE : E 0 1 = E 1 0 := by
    apply mul_left_cancel₀ C0ne
    linear_combination (D.c 0 : ℂ) ^ 2 * (row0 - row0') - (f02 - f20) + D.q * dl
  have hn := D.hn hq
  have nn : conj (D.h 0) * D.h 0 + conj (D.h 1) * D.h 1 + conj (D.h 2) * D.h 2 - 1 = 0 := by
    linear_combination hn
  have m0 : conj (D.h 0) * D.h 0 * (D.c 0 : ℂ) ^ 2 * x0 - z0 * Z0 = 0 := by
    rw [dx0, dz0, dZ0]; ring
  have m1 : conj (D.h 1) * D.h 1 * (D.c 1 : ℂ) ^ 2 * x1 - z1 * Z1 = 0 := by
    rw [dx1, dz1, dZ1]; ring
  have hY := tied_poly_Y D.q D.r (D.g 0) (D.g 1) z0 z1 Z0 Z1 x0 x1 (D.c 0 ^ 2) (D.c 1 ^ 2)
    (D.H 0 0) (D.H 1 1) (D.H 2 2) (E 0 1) (E 0 2) (E 1 2) _ _ _ dl row0
    (by rw [hE]; exact row1) (by linear_combination D.val) f02 f12 H22 nn m0 m1
  have s01 : E 0 1 * (D.g 1 * D.c 1 ^ 2 - D.g 0 * D.c 0 ^ 2) +
      2 * x0 * x1 * (D.g 1 * (D.g 1 * D.c 1 ^ 2) - D.g 0 * (D.g 0 * D.c 0 ^ 2)) +
      D.q * (D.g 0 - D.g 1) * (Z0 * z1) = 0 := by
    linear_combination conj (D.a 0) * D.a 1 * D.sym (by decide : (0 : Fin 3) ≠ 1)
  have t0 : Z0 * z1 ≠ 0 := by
    intro t
    have hE0 : E 0 1 + 2 * (D.g 0 + D.g 1) * x0 * x1 = 0 := by
      apply (mul_eq_zero.mp (_ : ((x0 + x1) * (D.c 0 : ℂ) ^ 2 * (D.c 1 : ℂ) ^ 2) * _ = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero xsum C0ne) C1ne)
      linear_combination hY + D.q * (x1 * D.c 1 ^ 2 + x0 * D.c 0 ^ 2) * t
    have hz : 2 * x0 * x1 * D.g 0 * D.g 1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2) = 0 := by
      linear_combination (D.g 1 * D.c 1 ^ 2 - D.g 0 * D.c 0 ^ 2) * hE0 - s01 +
        D.q * (D.g 0 - D.g 1) * t
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero x0ne) x1ne)
      D.g0ne) D.g1ne) D.csq_ne hz
  have RR : z0 * (D.H 0 0 - D.g 0 + 2 * D.g 0 * x0) * x1 * (1 - x0 - x1) +
      z1 * E 0 1 * (1 - x0 - x1) + 2 * D.g 1 * z1 * x0 * x1 * (1 - x0 - x1) +
      (-z0 - z1) * E 2 0 * x1 - (D.q + D.g 0) * z0 * x1 * (1 - x0 - x1) = 0 := by
    have hR := D.idR hq 0
    rw [D.Ydiag 0, D.Yoff (by decide : (1 : Fin 3) ≠ 0), D.Yoff (by decide : (2 : Fin 3) ≠ 0),
      D.g2c] at hR
    rw [hE, ← hx2, ← hz2]
    linear_combination D.a 0 * x1 * (conj (D.a 2) * D.a 2) * hR
  have hK := tied_poly_K D.q D.r (D.g 0) (D.g 1) z0 z1 Z0 Z1 x0 x1 (D.c 0 ^ 2) (D.c 1 ^ 2)
    (D.H 0 0) (D.H 2 2) (E 0 1) (E 0 2) (E 2 0) (E 2 1) _ _ _ dl row0 row2 hY f02 f20 f21
    H22 nn m0 m1 RR
  have hs : z0 + z1 = 0 := by
    apply (mul_eq_zero.mp (_ : (D.q * (Z0 * z1) * x0 * x1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hqc t0) x0ne) x1ne) D.csq_ne)
    linear_combination -hK
  have h2 : D.h 2 = 0 := by
    apply conjz
    apply (mul_eq_zero.mp (_ : _ * (D.c 2 * D.a 2) = 0)).resolve_right (mul_ne_zero D.c2ne (ha 2))
    linear_combination hz2 - hs
  have H20 : D.H 2 0 = -2 * D.g 0 * D.a 2 * conj (D.a 0) := by
    rw [h2] at e20
    apply mul_left_cancel₀ C0ne
    linear_combination e20
  have H21 : D.H 2 1 = -2 * D.g 1 * D.a 2 * conj (D.a 1) := by
    rw [h2] at e21
    apply mul_left_cancel₀ C1ne
    linear_combination e21
  have W := tied_det_W D.N D.h (fun k => D.Y k 0) (fun k => D.Y k 1) _ _ D.trN (D.Nfix hq)
    (fun i => D.key i 0) (fun i => D.key i 1)
  have y20 : D.Y 2 0 = D.c 2 * D.H 2 0 := by rw [D.Yoff (by decide), D.g2c]; ring
  have y21 : D.Y 2 1 = D.c 2 * D.H 2 1 := by rw [D.Yoff (by decide), D.g2c]; ring
  simp only [h2, y20, y21, H20, H21, Fin.isValue, if_true,
    if_neg (by decide : ¬ (1 : Fin 3) = 0), if_neg (by decide : ¬ (2 : Fin 3) = 0),
    if_neg (by decide : ¬ (0 : Fin 3) = 1), if_neg (by decide : ¬ (2 : Fin 3) = 1)] at W
  have w : D.c 0 ^ 2 * Z1 + D.c 1 ^ 2 * Z0 = 0 := by
    apply (mul_eq_zero.mp (_ : (2 * D.a 2 * D.c 2 * D.g 0 * D.g 1) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ha 2)) D.c2ne) D.g0ne) D.g1ne)
    rw [dZ0, dZ1]
    linear_combination D.c 0 * D.c 1 * W
  have hS : Z0 + Z1 = 0 := by
    have := congrArg conj hs
    simpa only [dz0, dz1, dZ0, dZ1, map_add, map_mul, map_zero, Complex.conj_conj,
      Complex.conj_ofReal] using this
  apply t0
  have : Z0 = 0 := by
    apply (mul_eq_zero.mp (_ : ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2) * _ = 0)).resolve_left D.csq_ne
    linear_combination w - D.c 0 ^ 2 * hS
  rw [this, zero_mul]

end TiedData
end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreTiedC

section -- RitzK3.CoreTiedD

/- Step 15, assembly: from `CoreData` to the normal form, and the six tie shapes. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexConjugate ComplexOrder

theorem tied_ritz_col (A Q : TiedMat) (d : Fin 3 → ℝ) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * tiedDiag d * Qᴴ) (p i : Fin 3) :
    A i 0 * Q 0 p + A i 1 * Q 1 p + A i 2 * Q 2 p = (d p : ℂ) * Q i p := by
  have h : A * Q = Q * tiedDiag d := by
    rw [hA, Matrix.mul_assoc (Q * tiedDiag d), hQ, mul_one]
  have e := congrArg (fun B : TiedMat => B i p) h
  beta_reduce at e
  rw [Matrix.mul_apply, tiedDiag, Matrix.mul_diagonal, Fin.sum_univ_three] at e
  rw [e, mul_comm]

theorem tied_col_norm (Q : TiedMat) (hQ : Qᴴ * Q = 1) (p : Fin 3) :
    conj (Q 0 p) * Q 0 p + conj (Q 1 p) * Q 1 p + conj (Q 2 p) * Q 2 p = 1 := by
  have h := congrArg (fun X : TiedMat => X p p) hQ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three] at h
  exact h

theorem tied_e_neg (D : CoreData) {i : Fin 3} (h : D.e i = -1) : D.h i < D.kap i := by
  have e := D.e_eq i
  by_cases hk : D.kap i < D.h i
  · rw [if_pos hk, h] at e; norm_num at e
  · exact lt_of_le_of_ne (not_lt.mp hk) (D.delta_ne i)

theorem tied_e_pos (D : CoreData) {i : Fin 3} (h : D.e i = 1) : D.kap i < D.h i := by
  by_contra hk
  have e := D.e_eq i
  rw [if_neg hk, h] at e; norm_num at e

/-- Everything except 15B, from the shape of `K` and the action of `N`. -/
theorem tied_core_normal (D : CoreData) (p : Fin 3) (q : ℝ) (b : Fin 3 → ℂ)
    (he : ∀ i, D.e i = if i = p then -1 else 1) (hu : CoreUntied D.h D.e)
    (hK : ∀ i j, D.K i j = (if i = j then (D.kap p : ℂ) else 0) + q * b i * conj (b j))
    (hNtr : D.N.trace = 1) (hqr : q + (D.kap p - D.h p) ≠ 0)
    (hb : q ≠ 0 → conj (b 0) * b 0 + conj (b 1) * b 1 + conj (b 2) * b 2 = 1)
    (hNb : q ≠ 0 → ∀ i, D.N i 0 * b 0 + D.N i 1 * b 1 + D.N i 2 * b 2 = b i)
    (hlow : q < 0 → ∃ i, D.h i < D.h p) :
    q = 0 ∧ 0 < D.c 0 ∧ ∀ i, D.U i p ≠ 0 := by
  have hM : D.M = D.U * tiedDiag D.e * D.Uᴴ :=
    tied_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
      (tied_signed D) hu D.M_trace
  obtain ⟨hs, hMe, -⟩ := tied_ritz_reflection D p he hM
  have hMM := tied_reflection_sq D.M _ D.M_herm hs hMe
  have htr : D.M.trace = D.N.trace := (tied_reflection_trace D _ hs hMe).trans hNtr.symm
  let E := core_oneTie_shift D (D.kap p) htr
  have hEK (i j : Fin 3) : E.K i j = q * b i * conj (b j) := by
    change D.K i j - (diagonal fun _ => (D.kap p : ℂ)) i j = _
    rw [hK, Matrix.diagonal_apply]; ring
  have hr : D.h p < D.kap p := tied_e_neg D (by rw [he, if_pos rfl])
  have hT := tied_T_entry E hMM
  have hHa (k i : Fin 3) := tied_ritz_col E.H E.U E.h E.U_unitary E.H_eq k i
  have hNK (i j : Fin 3) : E.N i 0 * E.K 0 j + E.N i 1 * E.K 1 j + E.N i 2 * E.K 2 j =
      q * b i * conj (b j) := by
    simp only [hEK]
    by_cases hq : q = 0
    · simp [hq]
    · have h : E.N i 0 * b 0 + E.N i 1 * b 1 + E.N i 2 * b 2 = b i := hNb hq i
      linear_combination (q : ℂ) * conj (b j) * h
  let F : TiedData := {
    c := D.c, g := D.g, H := E.H, N := D.N, a := fun i => D.U i p, h := b
    r := D.kap p - D.h p, q := q, Y := E.T
    c0 := D.c_zero, c01 := D.c_01, c12 := D.c_12, g01 := D.g_01, g1 := D.g_1, g2 := D.g_2
    r_pos := sub_pos.mpr hr, qr := hqr
    Hh := tied_hermitian_entry (tied_H_herm E)
    Nh := tied_hermitian_entry D.N_herm
    Yeq := by
      intro i j
      rw [hT]
      change _ = _ * (_ - _ * _)
      rw [← hMe i j]
      rfl
    ha := tied_col_norm D.U D.U_unitary p
    Ha := by
      intro i
      refine (hHa p i).trans ?_
      change ((D.h p - D.kap p : ℝ) : ℂ) * D.U i p = _
      push_cast; ring
    key := by
      intro i j
      have k := congrArg (fun B : TiedMat => B i j) E.eqY
      beta_reduce at k
      rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_three, hNK, Matrix.diagonal_apply] at k
      refine k.trans ?_
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        change _ * (D.c i : ℂ) = _ + (D.c i : ℂ) * (D.g i : ℂ)
        change (_ + (D.g i : ℂ)) * (D.c i : ℂ) = _
        ring
      · simp only [if_neg hij, add_zero]
        change _ * (D.c j : ℂ) = _
        ring
    trN := by
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hNtr
    val := by
      have v := E.value
      have a1 : (E.H * E.M).trace = E.H 0 0 + E.H 1 1 + E.H 2 2 -
          2 * ((D.h p - D.kap p : ℝ) : ℂ) := by
        have ent (i : Fin 3) : (E.H * E.M) i i = E.H i i -
            2 * ((D.h p - D.kap p : ℝ) : ℂ) * (conj (D.U i p) * D.U i p) := by
          have d := TiedData.delta_sum (E.H i) i 1
          have h1 : E.H i 0 * D.U 0 p + E.H i 1 * D.U 1 p + E.H i 2 * D.U 2 p =
            ((D.h p - D.kap p : ℝ) : ℂ) * D.U i p := hHa p i
          have h2 (k : Fin 3) : E.M k i = (if k = i then 1 else 0) -
            2 * D.U k p * conj (D.U i p) := hMe k i
          rw [Matrix.mul_apply, Fin.sum_univ_three, h2, h2, h2]
          linear_combination d - 2 * conj (D.U i p) * h1
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, ent]
        linear_combination -2 * ((D.h p - D.kap p : ℝ) : ℂ) * tied_col_norm D.U D.U_unitary p
      have a2 : (E.K * E.N).trace = q := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, hNK]
        by_cases hq : q = 0
        · simp [hq]
        · linear_combination (q : ℂ) * hb hq
      rw [a1, a2] at v
      change _ = ((2 * (D.g 0 + D.g 1) : ℝ) : ℂ) at v
      push_cast at v ⊢
      linear_combination v
    Ndiag := by
      intro i
      have h1 := tied_row_energy D.N D.N_herm D.N_contraction i
      have h2 : Complex.normSq (D.N i i) ≤ ∑ j, Complex.normSq (D.N i j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (D.N i j)) (Finset.mem_univ i)
      rw [Complex.normSq_apply] at h2
      nlinarith [mul_self_nonneg (D.N i i).im, mul_self_nonneg ((D.N i i).re - 1)]
    hn := hb
    Nfix := hNb
    low := by
      intro hq
      obtain ⟨k, hk⟩ := hlow hq
      refine ⟨D.h k - D.kap p, fun i => D.U i k, by linarith, ?_, fun i => hHa k i⟩
      by_contra hz
      push_neg at hz
      have := tied_col_norm D.U D.U_unitary k
      simp [hz] at this
    nodec := by
      intro i hi
      exact E.no_decoupling ⟨i, fun j hj => ⟨(hi j hj).1, (hEK i j).trans (hi j hj).2.1,
        (hi j hj).2.2.1, (hi j hj).2.2.2⟩⟩ }
  have hc : D.c 0 ≠ 0 := F.case15D
  have hc' : (F.c 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have ha := F.case15C hc'
  refine ⟨?_, lt_of_le_of_ne D.c_zero (Ne.symm hc), ha⟩
  by_contra hq
  exact F.case15A hc' hq ha

theorem tied_sandwich_entry (Q : TiedMat) (d : Fin 3 → ℂ) (i j : Fin 3) :
    (Q * diagonal d * Qᴴ) i j = ∑ k, Q i k * d k * conj (Q j k) := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; rfl

/-- A double tie of `K` containing the odd index `p`; `s` is the simple index. -/
theorem tied_pair_false (D : CoreData) (p s : Fin 3) (hps : s ≠ p)
    (he : ∀ i, D.e i = if i = p then -1 else 1) (hu : CoreUntied D.h D.e)
    (hk : ∀ i, i ≠ s → D.kap i = D.kap p) (hs : D.kap s ≠ D.kap p)
    (hqr : D.kap s - D.kap p + (D.kap p - D.h p) ≠ 0)
    (hlow : D.kap s - D.kap p < 0 → ∃ i, D.h i < D.h p) : False := by
  let b : Fin 3 → ℂ := fun i => D.V i s
  have hVV : D.V * D.Vᴴ = 1 := mul_eq_one_comm.mp D.V_unitary
  have hb : conj (b 0) * b 0 + conj (b 1) * b 1 + conj (b 2) * b 2 = 1 :=
    tied_col_norm D.V D.V_unitary s
  have hK (i j : Fin 3) : D.K i j = (if i = j then (D.kap p : ℂ) else 0) +
      ((D.kap s - D.kap p : ℝ) : ℂ) * b i * conj (b j) := by
    have h1 : ∑ k, D.V i k * conj (D.V j k) = if i = j then 1 else 0 := by
      have h := congrArg (fun X : TiedMat => X i j) hVV
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    rw [D.K_eq, tied_sandwich_entry]
    calc
      _ = ∑ k, ((D.kap p : ℂ) * (D.V i k * conj (D.V j k)) +
          if k = s then ((D.kap s - D.kap p : ℝ) : ℂ) * b i * conj (b j) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hks : k = s
        · subst hks; rw [if_pos rfl]; push_cast; ring
        · rw [if_neg hks, hk k hks]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq' Finset.univ s,
          if_pos (Finset.mem_univ s)]
        split_ifs <;> ring
  have iffs (i : Fin 3) : D.kap i = D.kap s ↔ i = s :=
    ⟨fun h => by_contra fun hi => hs (h.symm.trans (hk i hi)), fun h => by rw [h]⟩
  have iffp (i : Fin 3) : D.kap i = D.kap p ↔ i ≠ s :=
    ⟨fun h hi => hs (by rw [← hi, h]), hk i⟩
  have t1 := D.N_trace (D.kap s)
  have t2 := D.N_trace (D.kap p)
  simp only [iffs] at t1
  simp only [iffp] at t2
  have es : D.e s = 1 := by rw [he, if_neg hps]
  rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s), es] at t1
  have hNtr : D.N.trace = 1 := by
    have hsum : (diagonal fun i => if i = s then (1 : ℂ) else 0) +
        (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) = (1 : TiedMat) := by
      rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases hi : i = s <;> simp [hi]
    have hP : D.V * (diagonal fun i => if i = s then (1 : ℂ) else 0) * D.Vᴴ +
        D.V * (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) * D.Vᴴ = 1 := by
      rw [← add_mul, ← mul_add, hsum, mul_one, hVV]
    have hE := tied_signsum D p he
    calc
      D.N.trace = (D.N * 1).trace := by rw [mul_one]
      _ = ((1 : ℝ) : ℂ) + ∑ i, if i ≠ s then (D.e i : ℂ) else 0 := by
        rw [← hP, mul_add, Matrix.trace_add, t1, t2]
      _ = ∑ i, (D.e i : ℂ) := by
        rw [← es]
        have : ((D.e s : ℝ) : ℂ) = ∑ i, if i = s then (D.e i : ℂ) else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = s <;> simp [hi]
      _ = 1 := hE
  have hq : D.kap s - D.kap p ≠ 0 := sub_ne_zero.mpr hs
  have hqc : ((D.kap s - D.kap p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  -- `b* N b = 1`
  have hbNb : conj (b 0) * (D.N 0 0 * b 0 + D.N 0 1 * b 1 + D.N 0 2 * b 2) +
      conj (b 1) * (D.N 1 0 * b 0 + D.N 1 1 * b 1 + D.N 1 2 * b 2) +
      conj (b 2) * (D.N 2 0 * b 0 + D.N 2 1 * b 1 + D.N 2 2 * b 2) = 1 := by
    have ent (i j : Fin 3) :
        (D.V * (diagonal fun k => if k = s then (1 : ℂ) else 0) * D.Vᴴ) i j =
          b i * conj (b j) := by
      rw [tied_sandwich_entry]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    obtain ⟨P, hP⟩ : ∃ P : TiedMat,
        P = D.V * (diagonal fun k => if k = s then (1 : ℂ) else 0) * D.Vᴴ := ⟨_, rfl⟩
    rw [← hP] at t1 ent
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, ent,
      Complex.ofReal_one] at t1
    linear_combination t1
  have hNb (i : Fin 3) : D.N i 0 * b 0 + D.N i 1 * b 1 + D.N i 2 * b 2 = b i := by
    have comm (j : Fin 3) := congrArg (fun B : TiedMat => B i j) D.N_comm
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hK] at comm
    have d1 (j : Fin 3) := TiedData.delta_sum (D.N i) j (D.kap p)
    have d2 (j : Fin 3) := TiedData.delta_sum (fun k => D.N k j) i (D.kap p)
    beta_reduce at d2
    have flip (k : Fin 3) : (if i = k then (D.kap p : ℂ) else 0) =
        if k = i then (D.kap p : ℂ) else 0 := by simp only [eq_comm]
    simp only [flip] at comm
    apply mul_left_cancel₀ hqc
    linear_combination b 0 * (comm 0 - d1 0 + d2 0) + b 1 * (comm 1 - d1 1 + d2 1) +
      b 2 * (comm 2 - d1 2 + d2 2) -
      ((D.kap s - D.kap p : ℝ) : ℂ) * (D.N i 0 * b 0 + D.N i 1 * b 1 + D.N i 2 * b 2) * hb +
      ((D.kap s - D.kap p : ℝ) : ℂ) * b i * hbNb
  exact hq (tied_core_normal D p _ b he hu hK hNtr hqr (fun _ => hb) (fun _ => hNb) hlow).1

theorem tied_triple_false (D : CoreData) (p : Fin 3)
    (he : ∀ i, D.e i = if i = p then -1 else 1) (hu : CoreUntied D.h D.e)
    (hk : CoreTriple D.kap) : False := by
  have hr : D.h p < D.kap p := tied_e_neg D (by rw [he, if_pos rfl])
  have hK (i j : Fin 3) : D.K i j = (if i = j then (D.kap p : ℂ) else 0) +
      ((0 : ℝ) : ℂ) * (0 : Fin 3 → ℂ) i * conj ((0 : Fin 3 → ℂ) j) := by
    have hd : (diagonal fun i => (D.kap i : ℂ)) = (D.kap p : ℂ) • (1 : TiedMat) := by
      rw [Matrix.smul_one_eq_diagonal]
      congr 1
      funext k
      rw [hk k, hk p]
    rw [D.K_eq, hd, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      mul_eq_one_comm.mp D.V_unitary, Matrix.smul_apply, Matrix.one_apply]
    simp
  have hNtr := (tied_triple_trace D hk).trans (tied_signsum D p he)
  obtain ⟨-, hc, ha⟩ := tied_core_normal D p 0 0 he hu hK hNtr
    (by rw [zero_add]; exact (sub_pos.mpr hr).ne') (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (lt_irrefl _ h).elim)
  exact core_oneTie_15B_of_ritz_form D p hk hc ha he
    (tied_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
      (tied_signed D) hu D.M_trace)

theorem tied_norm1 (D : CoreData) (k01 : D.kap 0 = D.kap 1) (k2 : D.kap 2 < D.kap 1)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = -1) (e2 : D.e 2 = 1) (hu : CoreUntied D.h D.e) : False := by
  have h2 := tied_e_pos D e2
  have h21 : D.h 2 ≤ D.h 1 := D.h_antitone (by decide)
  refine tied_pair_false D 1 2 (by decide) ?_ hu ?_ k2.ne (by linarith) (fun _ => ⟨2, ?_⟩)
  · intro i; fin_cases i <;> simp [e0, e1, e2]
  · exact TiedData.all2 k01 rfl
  · refine lt_of_le_of_ne h21 fun h => ?_
    have := hu 2 1 h
    rw [e1, e2] at this; norm_num at this

theorem tied_norm2 (D : CoreData) (k12 : D.kap 1 = D.kap 2) (k0 : D.kap 1 < D.kap 0)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = 1) (e2 : D.e 2 = -1) (hu : CoreUntied D.h D.e) : False := by
  have h2 := tied_e_neg D e2
  refine tied_pair_false D 2 0 (by decide) ?_ hu ?_ (by linarith : D.kap 2 < D.kap 0).ne'
    (by linarith) (fun h => by linarith)
  · intro i; fin_cases i <;> simp [e0, e1, e2]
  · exact TiedData.all0 k12 rfl

theorem tied_norm3 (D : CoreData) (k : CoreTriple D.kap)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = 1) (e2 : D.e 2 = -1) (hu : CoreUntied D.h D.e) : False :=
  tied_triple_false D 2 (by intro i; fin_cases i <;> simp [e0, e1, e2]) hu k

theorem tied_neg_untied (D : CoreData) (hu : CoreUntied D.h D.e) :
    CoreUntied (core_tied_negate D).h (core_tied_negate D).e := by
  intro i j h
  change -D.h (tiedRev i) = -D.h (tiedRev j) at h
  change -D.e (tiedRev i) = -D.e (tiedRev j)
  rw [hu _ _ (neg_injective h)]

theorem tied_neg_kap (D : CoreData) :
    (core_tied_negate D).kap 0 = -D.kap 2 ∧ (core_tied_negate D).kap 1 = -D.kap 1 ∧
      (core_tied_negate D).kap 2 = -D.kap 0 := ⟨rfl, rfl, rfl⟩

theorem tied_neg_e (D : CoreData) :
    (core_tied_negate D).e 0 = -D.e 2 ∧ (core_tied_negate D).e 1 = -D.e 1 ∧
      (core_tied_negate D).e 2 = -D.e 0 := ⟨rfl, rfl, rfl⟩

theorem tied_adjacent (D : CoreData) {i j : Fin 3} (hij : i ≤ j) (hk : D.kap i = D.kap j)
    (hne : D.e i ≠ D.e j) : D.e i = 1 ∧ D.e j = -1 := by
  rcases tied_signed D i with hi | hi <;> rcases tied_signed D j with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · exact ⟨hi, hj⟩
  · have := tied_e_neg D hi
    have := tied_e_pos D hj
    have := D.h_antitone hij
    linarith
  · exact (hne (hi.trans hj.symm)).elim

theorem coreKPair01_proved : CoreKPair01 := by
  rintro D ⟨k01, k2⟩ ht hu
  have hne : D.e 0 ≠ D.e 1 := by
    intro h
    apply ht
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h
      | exact h.symm
      | (exfalso; simp at hij; linarith)
  obtain ⟨e0, e1⟩ := tied_adjacent D (by decide : (0 : Fin 3) ≤ 1) k01 hne
  rcases tied_signed D 2 with e2 | e2
  · exact tied_norm1 D k01 k2 e0 e1 e2 hu
  · obtain ⟨a0, a1, a2⟩ := tied_neg_kap D
    obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    exact tied_norm2 (core_tied_negate D) (by rw [a1, a2, k01]) (by rw [a0, a1]; linarith)
      (by rw [b0, e2, neg_neg]) (by rw [b1, e1, neg_neg]) (by rw [b2, e0]) (tied_neg_untied D hu)

theorem coreKPair12_proved : CoreKPair12 := by
  rintro D ⟨k12, k0⟩ ht hu
  have hne : D.e 1 ≠ D.e 2 := by
    intro h
    apply ht
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h
      | exact h.symm
      | (exfalso; simp at hij; linarith)
  obtain ⟨e1, e2⟩ := tied_adjacent D (by decide : (1 : Fin 3) ≤ 2) k12 hne
  rcases tied_signed D 0 with e0 | e0
  · exact tied_norm2 D k12 k0 e0 e1 e2 hu
  · obtain ⟨a0, a1, a2⟩ := tied_neg_kap D
    obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    exact tied_norm1 (core_tied_negate D) (by rw [a0, a1, k12]) (by rw [a1, a2]; linarith)
      (by rw [b0, e2, neg_neg]) (by rw [b1, e1]) (by rw [b2, e0, neg_neg]) (tied_neg_untied D hu)

theorem coreKTriple_proved : CoreKTriple := by
  intro D k ht hu
  have k1 := k 1
  have k2 := k 2
  have hne : D.e 0 ≠ D.e 2 := by
    intro h
    have h1 : D.e 0 = D.e 1 := by
      by_contra h1
      obtain ⟨x0, x1⟩ := tied_adjacent D (by decide : (0 : Fin 3) ≤ 1) k1.symm h1
      have hx : D.e 1 ≠ D.e 2 := fun h' => h1 (h.trans h'.symm)
      obtain ⟨y1, -⟩ := tied_adjacent D (by decide : (1 : Fin 3) ≤ 2) (k1.trans k2.symm) hx
      rw [x1] at y1; norm_num at y1
    apply ht
    intro i j _
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h
      | exact h.symm
      | exact h1
      | exact h1.symm
      | exact h1.symm.trans h
      | exact h.symm.trans h1
  obtain ⟨e0, e2⟩ := tied_adjacent D (by decide : (0 : Fin 3) ≤ 2) k2.symm hne
  rcases tied_signed D 1 with e1 | e1
  · exact tied_norm3 D k e0 e1 e2 hu
  · obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    refine tied_norm3 (core_tied_negate D) (fun i => ?_)
      (by rw [b0, e2, neg_neg]) (by rw [b1, e1, neg_neg]) (by rw [b2, e0]) (tied_neg_untied D hu)
    change -D.kap (tiedRev i) = -D.kap (tiedRev 0)
    rw [k (tiedRev i), k (tiedRev 0)]

theorem tied_untied_neg {d e : Fin 3 → ℝ} : CoreUntied d (fun i => -e i) ↔ CoreUntied d e :=
  ⟨fun h i j hij => neg_injective (h i j hij), fun h i j hij => congrArg Neg.neg (h i j hij)⟩

theorem coreHPair01_proved : CoreHPair01 := fun D h ht hu =>
  coreKPair01_proved (core_tied_swap D) h (fun h' => ht (tied_untied_neg.mp h'))
    (tied_untied_neg.mpr hu)

theorem coreHPair12_proved : CoreHPair12 := fun D h ht hu =>
  coreKPair12_proved (core_tied_swap D) h (fun h' => ht (tied_untied_neg.mp h'))
    (tied_untied_neg.mpr hu)

theorem coreHTriple_proved : CoreHTriple := fun D h ht hu =>
  coreKTriple_proved (core_tied_swap D) h (fun h' => ht (tied_untied_neg.mp h'))
    (tied_untied_neg.mpr hu)

/-- Step 15: the odd value cannot be tied on exactly one side. -/
theorem coreExactlyOneTied_proved : CoreExactlyOneTied :=
  core_exactlyOneTied_of_shapes coreHPair01_proved coreHPair12_proved coreHTriple_proved
    coreKPair01_proved coreKPair12_proved coreKTriple_proved

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreTiedD

section -- RitzK3.CoreBothC

/- Step 16a, assembly: every both-tied `CoreData` has the normal form of `BothData`
(up to negation), and the k = 3 core is impossible. -/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexConjugate ComplexOrder

/-- A double tie at value `t` with simple index `s` of sign `+1`, total sign `1`. -/
theorem both_pair (A Q N : TiedMat) (d e : Fin 3 → ℝ) (t : ℝ) (s : Fin 3)
    (hQ : Qᴴ * Q = 1) (hA : A = Q * tiedDiag d * Qᴴ) (hcomm : N * A = A * N)
    (hk : ∀ i, i ≠ s → d i = t) (hs : d s ≠ t)
    (htr : ∀ t : ℝ,
      (N * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
        ∑ i, if d i = t then (e i : ℂ) else 0)
    (es : e s = 1) (hE : ∑ i, (e i : ℂ) = 1) :
    N.trace = 1 ∧
    (∀ i j, A i j = (if i = j then (t : ℂ) else 0) +
      ((d s - t : ℝ) : ℂ) * Q i s * conj (Q j s)) ∧
    ∀ i, N i 0 * Q 0 s + N i 1 * Q 1 s + N i 2 * Q 2 s = Q i s := by
  let b : Fin 3 → ℂ := fun i => Q i s
  have hVV : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hb : conj (b 0) * b 0 + conj (b 1) * b 1 + conj (b 2) * b 2 = 1 :=
    tied_col_norm Q hQ s
  have hK (i j : Fin 3) : A i j = (if i = j then (t : ℂ) else 0) +
      ((d s - t : ℝ) : ℂ) * b i * conj (b j) := by
    have h1 : ∑ k, Q i k * conj (Q j k) = if i = j then 1 else 0 := by
      have h := congrArg (fun X : TiedMat => X i j) hVV
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    rw [hA, tied_sandwich_entry]
    calc
      _ = ∑ k, ((t : ℂ) * (Q i k * conj (Q j k)) +
          if k = s then ((d s - t : ℝ) : ℂ) * b i * conj (b j) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hks : k = s
        · subst hks; rw [if_pos rfl]; push_cast; ring
        · rw [if_neg hks, hk k hks]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq' Finset.univ s,
          if_pos (Finset.mem_univ s)]
        split_ifs <;> ring
  have iffs (i : Fin 3) : d i = d s ↔ i = s :=
    ⟨fun h => by_contra fun hi => hs (h.symm.trans (hk i hi)), fun h => by rw [h]⟩
  have iffp (i : Fin 3) : d i = t ↔ i ≠ s :=
    ⟨fun h hi => hs (by rw [← hi, h]), hk i⟩
  have t1 := htr (d s)
  have t2 := htr t
  simp only [iffs] at t1
  simp only [iffp] at t2
  rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s), es] at t1
  have hNtr : N.trace = 1 := by
    have hsum : (diagonal fun i => if i = s then (1 : ℂ) else 0) +
        (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) = (1 : TiedMat) := by
      rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases hi : i = s <;> simp [hi]
    have hP : Q * (diagonal fun i => if i = s then (1 : ℂ) else 0) * Qᴴ +
        Q * (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) * Qᴴ = 1 := by
      rw [← add_mul, ← mul_add, hsum, mul_one, hVV]
    calc
      N.trace = (N * 1).trace := by rw [mul_one]
      _ = ((1 : ℝ) : ℂ) + ∑ i, if i ≠ s then (e i : ℂ) else 0 := by
        rw [← hP, mul_add, Matrix.trace_add, t1, t2]
      _ = ∑ i, (e i : ℂ) := by
        rw [← es]
        have : ((e s : ℝ) : ℂ) = ∑ i, if i = s then (e i : ℂ) else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = s <;> simp [hi]
      _ = 1 := hE
  have hq : d s - t ≠ 0 := sub_ne_zero.mpr hs
  have hqc : ((d s - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  -- `b* N b = 1`
  have hbNb : conj (b 0) * (N 0 0 * b 0 + N 0 1 * b 1 + N 0 2 * b 2) +
      conj (b 1) * (N 1 0 * b 0 + N 1 1 * b 1 + N 1 2 * b 2) +
      conj (b 2) * (N 2 0 * b 0 + N 2 1 * b 1 + N 2 2 * b 2) = 1 := by
    have ent (i j : Fin 3) :
        (Q * (diagonal fun k => if k = s then (1 : ℂ) else 0) * Qᴴ) i j =
          b i * conj (b j) := by
      rw [tied_sandwich_entry]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    obtain ⟨P, hP⟩ : ∃ P : TiedMat,
        P = Q * (diagonal fun k => if k = s then (1 : ℂ) else 0) * Qᴴ := ⟨_, rfl⟩
    rw [← hP] at t1 ent
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, ent,
      Complex.ofReal_one] at t1
    linear_combination t1
  have hNb (i : Fin 3) : N i 0 * b 0 + N i 1 * b 1 + N i 2 * b 2 = b i := by
    have comm (j : Fin 3) := congrArg (fun B : TiedMat => B i j) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hK] at comm
    have d1 (j : Fin 3) := TiedData.delta_sum (N i) j (t)
    have d2 (j : Fin 3) := TiedData.delta_sum (fun k => N k j) i (t)
    beta_reduce at d2
    have flip (k : Fin 3) : (if i = k then (t : ℂ) else 0) =
        if k = i then (t : ℂ) else 0 := by simp only [eq_comm]
    simp only [flip] at comm
    apply mul_left_cancel₀ hqc
    linear_combination b 0 * (comm 0 - d1 0 + d2 0) + b 1 * (comm 1 - d1 1 + d2 1) +
      b 2 * (comm 2 - d1 2 + d2 2) -
      ((d s - t : ℝ) : ℂ) * (N i 0 * b 0 + N i 1 * b 1 + N i 2 * b 2) * hb +
      ((d s - t : ℝ) : ℂ) * b i * hbNb
  exact ⟨hNtr, hK, hNb⟩

theorem both_normal_false (D : CoreData) (k01 : D.kap 0 = D.kap 1) (k2 : D.kap 2 < D.kap 1)
    (h12 : D.h 1 = D.h 2) (h0 : D.h 1 < D.h 0)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = -1) (e2 : D.e 2 = 1) : False := by
  have hE : ∑ i, (D.e i : ℂ) = 1 := by
    rw [Fin.sum_univ_three, e0, e1, e2]; push_cast; ring
  obtain ⟨trM, hH, Mf⟩ := both_pair D.H D.U D.M D.h D.e (D.h 1) 0 D.U_unitary D.H_eq D.M_comm
    (TiedData.all0 rfl h12.symm) h0.ne' D.M_trace e0 hE
  obtain ⟨trN, hK, Nf⟩ := both_pair D.K D.V D.N D.kap D.e (D.kap 1) 2 D.V_unitary D.K_eq D.N_comm
    (TiedData.all2 k01 rfl) k2.ne D.N_trace e2 hE
  have hr : D.h 1 < D.kap 1 := tied_e_neg D e1
  have hhf := tied_col_norm D.U D.U_unitary 0
  have hhh := tied_col_norm D.V D.V_unitary 2
  let E := core_oneTie_shift D (D.kap 1) (trM.trans trN.symm)
  have EH (i j : Fin 3) : E.H i j = (if i = j then -((D.kap 1 - D.h 1 : ℝ) : ℂ) else 0) +
      ((D.h 0 - D.h 1 : ℝ) : ℂ) * D.U i 0 * conj (D.U j 0) := by
    change D.H i j - (diagonal fun _ => (D.kap 1 : ℂ)) i j = _
    rw [hH, Matrix.diagonal_apply]
    split_ifs <;> push_cast <;> ring
  have EK (i j : Fin 3) : E.K i j =
      -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * D.V i 2 * conj (D.V j 2) := by
    change D.K i j - (diagonal fun _ => (D.kap 1 : ℂ)) i j = _
    rw [hK, Matrix.diagonal_apply]
    split_ifs <;> push_cast <;> ring
  have Mh := tied_hermitian_entry D.M_herm
  have Nh := tied_hermitian_entry D.N_herm
  have HM (i j : Fin 3) : (E.H * E.M) i j = -((D.kap 1 - D.h 1 : ℝ) : ℂ) * D.M i j +
      ((D.h 0 - D.h 1 : ℝ) : ℂ) * D.U i 0 * conj (D.U j 0) := by
    have m := congrArg conj (Mf j)
    simp only [map_add, map_mul, Mh] at m
    have d := TiedData.delta_sum (fun k => D.M k j) i (-((D.kap 1 - D.h 1 : ℝ) : ℂ))
    beta_reduce at d
    have fl (k : Fin 3) : (if i = k then -((D.kap 1 - D.h 1 : ℝ) : ℂ) else 0) =
        if k = i then -((D.kap 1 - D.h 1 : ℝ) : ℂ) else 0 := by simp only [eq_comm]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [EH, fl]
    change _ * D.M 0 j + _ * D.M 1 j + _ * D.M 2 j = _
    linear_combination d + ((D.h 0 - D.h 1 : ℝ) : ℂ) * D.U i 0 * m
  have NK (i j : Fin 3) : (E.N * E.K) i j =
      -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * D.V i 2 * conj (D.V j 2) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [EK]
    change D.N i 0 * _ + D.N i 1 * _ + D.N i 2 * _ = _
    linear_combination -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * conj (D.V j 2) * Nf i
  have trM' : D.M 0 0 + D.M 1 1 + D.M 2 2 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using trM
  have trN' : D.N 0 0 + D.N 1 1 + D.N 2 2 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using trN
  let F : BothData := {
    c := D.c, g := D.g, f := fun i => D.U i 0, h := fun i => D.V i 2
    M := D.M, N := D.N, Y := E.T
    r := D.kap 1 - D.h 1, P := D.h 0 - D.h 1, Q := D.kap 1 - D.kap 2
    c0 := D.c_zero, c01 := D.c_01, c12 := D.c_12, g01 := D.g_01, g1 := D.g_1, g2 := D.g_2
    r_pos := sub_pos.mpr hr, P_pos := sub_pos.mpr h0, Q_pos := sub_pos.mpr k2
    val := by
      have v := E.value
      rw [Matrix.trace_mul_comm E.K E.N] at v
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, HM, NK] at v
      change _ = ((2 * (D.g 0 + D.g 1) : ℝ) : ℂ) at v
      have v' : ((D.h 0 - D.h 1 + (D.kap 1 - D.kap 2) - (D.kap 1 - D.h 1) : ℝ) : ℂ) =
          ((2 * (D.g 0 + D.g 1) : ℝ) : ℂ) := by
        rw [← v]
        push_cast
        linear_combination ((D.kap 1 : ℂ) - D.h 1) * trM' - ((D.h 0 : ℂ) - D.h 1) * hhf -
          ((D.kap 1 : ℂ) - D.kap 2) * hhh
      exact_mod_cast v'
    Mh := Mh, Nh := Nh, trM := trM', trN := trN', hf := hhf, hh := hhh, Mf := Mf, Nf := Nf
    eqX := by
      intro i j
      have k := congrArg (fun B : TiedMat => B i j) E.eqX
      beta_reduce at k
      rw [Matrix.diagonal_mul, Matrix.sub_apply, HM, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply] at k
      refine k.trans ?_
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        change (D.c i : ℂ) * (_ - (D.g i : ℂ)) = _
        ring
      · simp only [if_neg hij, sub_zero]
        rfl
    eqY := by
      intro i j
      have k := congrArg (fun B : TiedMat => B i j) E.eqY
      beta_reduce at k
      rw [Matrix.mul_diagonal, Matrix.add_apply, NK, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply] at k
      refine k.trans ?_
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        change (_ + (D.g i : ℂ)) * (D.c i : ℂ) = _
        ring
      · simp only [if_neg hij, add_zero]
        rfl
    nodec := by
      intro i hi
      refine E.no_decoupling ⟨i, fun j hj => ?_⟩
      obtain ⟨a, b, c, d⟩ := hi j hj
      refine ⟨?_, ?_, c, d⟩
      · rw [EH, if_neg (Ne.symm hj)]
        linear_combination ((D.h 0 - D.h 1 : ℝ) : ℂ) * a
      · rw [EK]
        linear_combination -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * b }
  exact F.impossible

/-- On a tie of `H` with different signs the earlier sign is `-1`. -/
theorem both_adjacent_h (D : CoreData) {i j : Fin 3} (hij : i ≤ j) (hk : D.h i = D.h j)
    (hne : D.e i ≠ D.e j) : D.e i = -1 ∧ D.e j = 1 := by
  rcases tied_signed D i with hi | hi <;> rcases tied_signed D j with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · have := tied_e_pos D hi
    have := tied_e_neg D hj
    have := D.kap_antitone hij
    linarith
  · exact ⟨hi, hj⟩
  · exact (hne (hi.trans hj.symm)).elim

theorem both_exists (d e : Fin 3 → ℝ) (h : ¬ CoreUntied d e) :
    ∃ i j, i ≤ j ∧ d i = d j ∧ e i ≠ e j := by
  simp only [CoreUntied, not_forall] at h
  obtain ⟨i, j, hd, he⟩ := h
  rcases le_total i j with hij | hij
  · exact ⟨i, j, hij, hd, he⟩
  · exact ⟨j, i, hij, hd.symm, Ne.symm he⟩

/-- `CoreData` with both spectra tied has the middle pattern: `K` tied exactly on `{0,1}` and
`H` exactly on `{1,2}`, or the image of this under negation. -/
theorem both_shape (D : CoreData) (hh : ¬ CoreUntied D.h D.e) (hk : ¬ CoreUntied D.kap D.e) :
    (D.e 0 = 1 ∧ D.e 1 = -1 ∧ D.e 2 = 1 ∧ D.kap 0 = D.kap 1 ∧ D.h 1 = D.h 2) ∨
    (D.e 0 = -1 ∧ D.e 1 = 1 ∧ D.e 2 = -1 ∧ D.kap 1 = D.kap 2 ∧ D.h 0 = D.h 1) := by
  obtain ⟨i, j, hij, hd, he⟩ := both_exists _ _ hk
  obtain ⟨k, l, hkl, hd', he'⟩ := both_exists _ _ hh
  obtain ⟨a, b⟩ := tied_adjacent D hij hd he
  obtain ⟨a', b'⟩ := both_adjacent_h D hkl hd' he'
  have n : ¬ (1 : ℝ) = -1 := by norm_num
  have n' : ¬ (-1 : ℝ) = 1 := by norm_num
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all

theorem coreBothTied_proved : CoreBothTied := by
  intro D hh hk
  rcases both_shape D hh hk with ⟨e0, e1, e2, k, h⟩ | ⟨e0, e1, e2, k, h⟩
  · have a0 := tied_e_pos D e0
    have a1 := tied_e_neg D e1
    have a2 := tied_e_pos D e2
    exact both_normal_false D k (by linarith) h (by linarith) e0 e1 e2
  · have a0 := tied_e_neg D e0
    have a1 := tied_e_pos D e1
    have a2 := tied_e_neg D e2
    obtain ⟨x0, x1, x2⟩ := tied_neg_kap D
    obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    have y0 : (core_tied_negate D).h 0 = -D.h 2 := rfl
    have y1 : (core_tied_negate D).h 1 = -D.h 1 := rfl
    have y2 : (core_tied_negate D).h 2 = -D.h 0 := rfl
    exact both_normal_false (core_tied_negate D) (by rw [x0, x1, k]) (by rw [x1, x2]; linarith)
      (by rw [y1, y2, h]) (by rw [y0, y1]; linarith) (by rw [b0, e2, neg_neg]) (by rw [b1, e1])
      (by rw [b2, e0, neg_neg])

/-- LINK 4: the finite 3 x 3 core is contradictory. -/
theorem coreImpossible_proved : CoreImpossible :=
  core_impossible_of_tied coreExactlyOneTied_proved coreBothTied_proved

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.CoreBothC

section -- RitzK3.Spectral

/-
UNCOMPILED DRAFT, PARTIAL (k = 3 only), NOT A VERIFIED RESULT.

No Lean, lake or Mathlib has been run on this file. It targets Lean v4.33.1 and
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Contents: spectral tools for Hermitian complex matrices (ordered diagonalisation, both halves of
Courant-Fischer, counting above a level, comparison of two ordered spectra, the trace inequality),
and proofs of `lemmaT`, `weyl`, `spread_compression`, `lemmaA_k3` from `Foundations.lean` under the
names `<name>_proved`. The `sorry` versions are not used. Helper names start with `sp_`.
No `sorry`, no axioms and no `native_decide` are used.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Dimension counts with linear functionals -/

/-- Fewer functionals than dimensions have a common nonzero zero. -/
theorem sp_exists_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (φ : ι → E →ₗ[ℂ] ℂ) (h : Fintype.card ι < Module.finrank ℂ E) :
    ∃ x : E, x ≠ 0 ∧ ∀ i, φ i x = 0 := by
  have h1 : Module.finrank ℂ (ι → ℂ) < Module.finrank ℂ E := by
    rw [Module.finrank_pi]
    exact h
  have hker : LinearMap.ker (LinearMap.pi φ) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h1
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h2 : LinearMap.pi φ x = 0 := LinearMap.mem_ker.1 hx
  exact ⟨x, hx0, fun i => congrFun h2 i⟩

/-- The same count with two families, each restricted to a set of indices. -/
theorem sp_exists_two {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n m : ℕ} (c : Fin n → E →ₗ[ℂ] ℂ) (e : Fin m → E →ₗ[ℂ] ℂ)
    (S : Finset (Fin n)) (T : Finset (Fin m))
    (h : S.card + T.card < Module.finrank ℂ E) :
    ∃ x : E, x ≠ 0 ∧ (∀ j ∈ S, c j x = 0) ∧ ∀ j ∈ T, e j x = 0 := by
  have hcard : Fintype.card (S ⊕ T) < Module.finrank ℂ E := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact h
  obtain ⟨x, hx0, hx⟩ := sp_exists_ne_zero
    (Sum.elim (fun a : S => c a.1) (fun a : T => e a.1)) hcard
  exact ⟨x, hx0, fun j hj => hx (Sum.inl ⟨j, hj⟩), fun j hj => hx (Sum.inr ⟨j, hj⟩)⟩

/-! ## 2. Comparing two ordered families

`c` and `e` are the coordinates of a vector in two eigenbases, `N` is the squared norm. -/

theorem sp_window_lower {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : Fin n → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (hlam : Antitone lam) (x : E) (i : Fin n)
    (hx : ∀ j ∈ Finset.Ioi i, c j x = 0) :
    lam i * ∑ j, ‖c j x‖ ^ 2 ≤ ∑ j, lam j * ‖c j x‖ ^ 2 := by
  refine rayleigh_lower lam (fun j => ‖c j x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖c j x‖ ^ 2 = 0
  rw [hx j (Finset.mem_Ioi.2 hj), norm_zero]
  norm_num

theorem sp_window_upper {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : Fin n → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (hlam : Antitone lam) (x : E) (i : Fin n)
    (hx : ∀ j ∈ Finset.Iio i, c j x = 0) :
    ∑ j, lam j * ‖c j x‖ ^ 2 ≤ lam i * ∑ j, ‖c j x‖ ^ 2 := by
  refine rayleigh_upper lam (fun j => ‖c j x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖c j x‖ ^ 2 = 0
  rw [hx j (Finset.mem_Iio.2 hj), norm_zero]
  norm_num

/-- If the form of `lam` is at most the form of `mu` plus `r N`, then `lam i ≤ mu k + r` for
`k ≤ i`. Weyl and the upper half of Cauchy interlacing are special cases. -/
theorem sp_compare_upper {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (c : Fin n → E →ₗ[ℂ] ℂ) (e : Fin m → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (mu : Fin m → ℝ)
    (hlam : Antitone lam) (hmu : Antitone mu) (N : E → ℝ) (hN : ∀ x, x ≠ 0 → 0 < N x)
    (hc : ∀ x, ∑ j, ‖c j x‖ ^ 2 = N x) (he : ∀ x, ∑ j, ‖e j x‖ ^ 2 = N x) (r : ℝ)
    (h : ∀ x, ∑ j, lam j * ‖c j x‖ ^ 2 ≤ ∑ j, mu j * ‖e j x‖ ^ 2 + r * N x)
    (i : Fin n) (k : Fin m) (hik : (k : ℕ) ≤ (i : ℕ)) : lam i ≤ mu k + r := by
  have hcard : (Finset.Ioi i).card + (Finset.Iio k).card < Module.finrank ℂ E := by
    rw [Fin.card_Ioi, Fin.card_Iio, hn]
    have hi := i.2
    omega
  obtain ⟨x, hx0, hxc, hxe⟩ := sp_exists_two c e _ _ hcard
  have h1 := sp_window_lower c lam hlam x i hxc
  have h2 := sp_window_upper e mu hmu x k hxe
  rw [hc x] at h1
  rw [he x] at h2
  have h3 := h x
  have h5 : lam i * N x ≤ (mu k + r) * N x := by
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right h5 (hN x hx0)

/-- The mirror statement, counting from the bottom: `m - k ≤ n - i`. -/
theorem sp_compare_lower {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (c : Fin n → E →ₗ[ℂ] ℂ) (e : Fin m → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (mu : Fin m → ℝ)
    (hlam : Antitone lam) (hmu : Antitone mu) (N : E → ℝ) (hN : ∀ x, x ≠ 0 → 0 < N x)
    (hc : ∀ x, ∑ j, ‖c j x‖ ^ 2 = N x) (he : ∀ x, ∑ j, ‖e j x‖ ^ 2 = N x) (r : ℝ)
    (h : ∀ x, ∑ j, mu j * ‖e j x‖ ^ 2 ≤ ∑ j, lam j * ‖c j x‖ ^ 2 + r * N x)
    (i : Fin n) (k : Fin m) (hik : (i : ℕ) + (m - 1 - (k : ℕ)) < n) : mu k ≤ lam i + r := by
  have hcard : (Finset.Iio i).card + (Finset.Ioi k).card < Module.finrank ℂ E := by
    rw [Fin.card_Ioi, Fin.card_Iio, hn]
    exact hik
  obtain ⟨x, hx0, hxc, hxe⟩ := sp_exists_two c e _ _ hcard
  have h1 := sp_window_upper c lam hlam x i hxc
  have h2 := sp_window_lower e mu hmu x k hxe
  rw [hc x] at h1
  rw [he x] at h2
  have h3 := h x
  have h5 : mu k * N x ≤ (lam i + r) * N x := by
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right h5 (hN x hx0)

/-! ## 3. Ordered diagonalisation of a Hermitian matrix -/

theorem sp_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (Complex.conj_mul' z).trans (Complex.ofReal_pow _ _).symm

/-- Reordering the columns of a diagonalising unitary. -/
theorem sp_diag_reindex {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℝ)
    (σ : Fin n ≃ Fin n) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (h3 : A = V * diagonal (fun i => (mu i : ℂ)) * Vᴴ) :
    (V.submatrix id σ)ᴴ * V.submatrix id σ = 1 ∧ V.submatrix id σ * (V.submatrix id σ)ᴴ = 1 ∧
      A = V.submatrix id σ * diagonal (fun i => (mu (σ i) : ℂ)) * (V.submatrix id σ)ᴴ := by
  have hct : (V.submatrix id σ)ᴴ = Vᴴ.submatrix σ id := conjTranspose_submatrix V id σ
  have hd : diagonal (fun i => (mu (σ i) : ℂ)) =
      (diagonal (fun i => (mu i : ℂ))).submatrix σ σ :=
    (submatrix_diagonal_equiv (fun i => (mu i : ℂ)) σ).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hct]
    have h := submatrix_mul_equiv Vᴴ V σ (Equiv.refl (Fin n)) σ
    rw [h1, submatrix_one_equiv] at h
    exact h
  · rw [hct, submatrix_mul_equiv, h2, submatrix_id_id]
  · rw [hct, hd, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    exact h3

/-- **Ordered spectral theorem** for the registry list `eigs`. -/
theorem sp_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ), Antitone lam ∧
      (∀ i : Fin n, (eigs A hA).getD (i : ℕ) 0 = lam i) ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, hA.eigenvalues (σ i) =
      hA.eigenvalues₀ ⟨(i : ℕ), by rw [Fintype.card_fin]; exact i.2⟩ := by
    refine ⟨(finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin _)), fun i => ?_⟩
    unfold Matrix.IsHermitian.eigenvalues
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have h1 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h3 : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    hA.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  obtain ⟨g1, g2, g3⟩ := sp_diag_reindex A _ hA.eigenvalues σ h1 h2 h3
  refine ⟨_, fun i => hA.eigenvalues (σ i), ?_, ?_, g1, g2, g3⟩
  · intro i j hij
    show hA.eigenvalues (σ j) ≤ hA.eigenvalues (σ i)
    rw [hσ i, hσ j]
    exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 hij)
  · intro i
    show _ = hA.eigenvalues (σ i)
    rw [eigs_getD A hA i i.2, hσ i]

/-! ### Forms in eigen-coordinates -/

/-- Coordinate `j` of a vector in the orthonormal basis formed by the columns of `U`. -/
noncomputable def spCoord {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj j ∘ₗ Uᴴ.mulVecLin

theorem spCoord_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (v : Fin n → ℂ) :
    spCoord U j v = (Uᴴ *ᵥ v) j := rfl

theorem sp_norm_dot {n : ℕ} (v : Fin n → ℂ) : (star v ⬝ᵥ v).re = ∑ j, ‖v j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sp_star_mul, Complex.ofReal_re]

theorem sp_dot_pos {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  rw [sp_norm_dot]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have h1 : 0 < ‖v j‖ ^ 2 := pow_pos (norm_pos_iff.2 hj) 2
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, h1⟩

theorem sp_isometry {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (v : Fin n → ℂ) :
    star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec]

theorem sp_compress {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin n → ℂ) :
    star v ⬝ᵥ ((Qᴴ * B * Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (B *ᵥ (Q *ᵥ v)) := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

theorem sp_diag_form {n : ℕ} (lam : Fin n → ℝ) (y : Fin n → ℂ) :
    (star y ⬝ᵥ (diagonal (fun i => (lam i : ℂ)) *ᵥ y)).re = ∑ j, lam j * ‖y j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : star (y j) * ((lam j : ℂ) * y j) = ((lam j * ‖y j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← sp_star_mul]
    ring
  rw [h, Complex.ofReal_re]

theorem sp_coord_norm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1)
    (v : Fin n → ℂ) : ∑ j, ‖spCoord U j v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have hQ : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU
  rw [← sp_isometry Uᴴ hQ v, sp_norm_dot]
  rfl

theorem sp_coord_form {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ)
    (hA : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) (v : Fin n → ℂ) :
    ∑ j, lam j * ‖spCoord U j v‖ ^ 2 = (star v ⬝ᵥ (A *ᵥ v)).re := by
  have h : A = (Uᴴ)ᴴ * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    rw [conjTranspose_conjTranspose]
    exact hA
  rw [h, sp_compress, sp_diag_form]
  rfl

/-! ## 4. Courant-Fischer and counting above a level -/

/-- Courant-Fischer, lower bound: a subspace of dimension more than `i` on which the form is at
least `t` forces the eigenvalue number `i` (from 0) to be at least `t`. -/
theorem sp_courant_fischer_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Submodule ℂ (Fin n → ℂ)) (t : ℝ) (i : ℕ) (hi : i < n) (hS : i < Module.finrank ℂ S)
    (h : ∀ v ∈ S, t * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    t ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hget, -, hU, hdec⟩ := sp_diag A hA
  have hg : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hget ⟨i, hi⟩
  rw [hg]
  have hcard : (∅ : Finset (Fin 0)).card + (Finset.Iio (⟨i, hi⟩ : Fin n)).card <
      Module.finrank ℂ S := by
    rw [Finset.card_empty, Fin.card_Iio, zero_add]
    exact hS
  obtain ⟨x, hx0, -, hx⟩ := sp_exists_two (fun _ : Fin 0 => (0 : S →ₗ[ℂ] ℂ))
    (fun j => spCoord U j ∘ₗ S.subtype) _ _ hcard
  have hv0 : (x : Fin n → ℂ) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have h1 := sp_window_upper (spCoord U) lam hlam (x : Fin n → ℂ) ⟨i, hi⟩ hx
  rw [sp_coord_norm U hU, sp_coord_form A U lam hdec] at h1
  exact le_of_mul_le_mul_right ((h x x.2).trans h1) (sp_dot_pos _ hv0)

/-- Courant-Fischer, upper bound: codimension at most `i`. -/
theorem sp_courant_fischer_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Submodule ℂ (Fin n → ℂ)) (t : ℝ) (i : ℕ) (hi : i < n) (hS : n ≤ i + Module.finrank ℂ S)
    (h : ∀ v ∈ S, (star v ⬝ᵥ (A *ᵥ v)).re ≤ t * (star v ⬝ᵥ v).re) :
    (eigs A hA).getD i 0 ≤ t := by
  obtain ⟨U, lam, hlam, hget, -, hU, hdec⟩ := sp_diag A hA
  have hg : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hget ⟨i, hi⟩
  rw [hg]
  have hcard : (∅ : Finset (Fin 0)).card + (Finset.Ioi (⟨i, hi⟩ : Fin n)).card <
      Module.finrank ℂ S := by
    rw [Finset.card_empty, Fin.card_Ioi, zero_add]
    show n - 1 - i < Module.finrank ℂ S
    omega
  obtain ⟨x, hx0, -, hx⟩ := sp_exists_two (fun _ : Fin 0 => (0 : S →ₗ[ℂ] ℂ))
    (fun j => spCoord U j ∘ₗ S.subtype) _ _ hcard
  have hv0 : (x : Fin n → ℂ) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have h1 := sp_window_lower (spCoord U) lam hlam (x : Fin n → ℂ) ⟨i, hi⟩ hx
  rw [sp_coord_norm U hU, sp_coord_form A U lam hdec] at h1
  exact le_of_mul_le_mul_right (h1.trans (h x x.2)) (sp_dot_pos _ hv0)

/-- Counting above a level, in the form used after `counting_rule`: if every subspace on which the
form exceeds `sig` has dimension at most `e`, then the eigenvalue number `e` (from 0) is at most
`sig`; so at most `e` eigenvalues exceed `sig`. -/
theorem sp_getD_le_of_count {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian)
    (sig : ℝ) (e : ℕ) (he : e < n)
    (h : ∀ Z : Submodule ℂ (Fin n → ℂ),
      (∀ v ∈ Z, v ≠ 0 → sig * (star v ⬝ᵥ v).re < (star v ⬝ᵥ (D *ᵥ v)).re) →
      Module.finrank ℂ Z ≤ e) :
    (eigs D hD).getD e 0 ≤ sig := by
  obtain ⟨U, lam, hlam, hget, -, hU, hdec⟩ := sp_diag D hD
  have hg : (eigs D hD).getD e 0 = lam ⟨e, he⟩ := hget ⟨e, he⟩
  rw [hg]
  by_contra hlt
  have hlt' : sig < lam ⟨e, he⟩ := not_le.1 hlt
  let φ : (Fin n → ℂ) →ₗ[ℂ] (Finset.Ioi (⟨e, he⟩ : Fin n) → ℂ) :=
    LinearMap.pi fun a => spCoord U a.1
  have hZ : Module.finrank ℂ (LinearMap.ker φ) ≤ e := by
    refine h _ fun v hv hv0 => ?_
    have h0 : φ v = 0 := LinearMap.mem_ker.1 hv
    have h1 := sp_window_lower (spCoord U) lam hlam v ⟨e, he⟩
      (fun j hj => congrFun h0 ⟨j, hj⟩)
    rw [sp_coord_norm U hU, sp_coord_form D U lam hdec] at h1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt' (sp_dot_pos v hv0)) h1
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank ℂ (LinearMap.range φ) ≤ n - 1 - e := by
    have h4 : Module.finrank ℂ (Finset.Ioi (⟨e, he⟩ : Fin n) → ℂ) = n - 1 - e := by
      rw [Module.finrank_pi, Fintype.card_coe, Fin.card_Ioi]
    exact (Submodule.finrank_le _).trans (le_of_eq h4)
  rw [Module.finrank_fin_fun] at h2
  omega

/-- The number of entries of a decreasing list above a level. -/
theorem sp_card_above_le {n : ℕ} (lam : Fin n → ℝ) (hlam : Antitone lam) (sig : ℝ) (e : Fin n)
    (he : lam e ≤ sig) : (Finset.univ.filter fun i => sig < lam i).card ≤ (e : ℕ) := by
  have hsub : (Finset.univ.filter fun i => sig < lam i) ⊆ Finset.Iio e := by
    intro i hi
    rw [Finset.mem_Iio]
    by_contra hei
    have h1 : lam i ≤ lam e := hlam (not_lt.1 hei)
    have h2 := (Finset.mem_filter.1 hi).2
    linarith
  exact (Finset.card_le_card hsub).trans (Fin.card_Iio e).le

/-! ## 5. Weyl and interlacing -/

/-- **Weyl's inequality** (statement of `weyl`). -/
theorem weyl_proved {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (r : ℝ) (hr : ∀ v : Fin n → ℂ,
      |(star v ⬝ᵥ ((A - B) *ᵥ v)).re| ≤ r * (star v ⬝ᵥ v).re) (i : ℕ) (hi : i < n) :
    |(eigs A hA).getD i 0 - (eigs B hB).getD i 0| ≤ r := by
  obtain ⟨U, lam, hlam, hgA, -, hU, hdA⟩ := sp_diag A hA
  obtain ⟨W, mu, hmu, hgB, -, hW, hdB⟩ := sp_diag B hB
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hgA ⟨i, hi⟩
  have h2 : (eigs B hB).getD i 0 = mu ⟨i, hi⟩ := hgB ⟨i, hi⟩
  have hdiff : ∀ v : Fin n → ℂ, |(star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (B *ᵥ v)).re| ≤
      r * (star v ⬝ᵥ v).re := by
    intro v
    have h := hr v
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h
    exact h
  have hAB : lam ⟨i, hi⟩ ≤ mu ⟨i, hi⟩ + r := by
    refine sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord U) (spCoord W) lam mu hlam hmu
      (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm U hU) (sp_coord_norm W hW) r ?_
      ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
    intro v
    rw [sp_coord_form A U lam hdA, sp_coord_form B W mu hdB]
    have h := (abs_le.1 (hdiff v)).2
    show _ ≤ _ + r * (star v ⬝ᵥ v).re
    linarith
  have hBA : mu ⟨i, hi⟩ ≤ lam ⟨i, hi⟩ + r := by
    refine sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord W) (spCoord U) mu lam hmu hlam
      (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm W hW) (sp_coord_norm U hU) r ?_
      ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
    intro v
    rw [sp_coord_form A U lam hdA, sp_coord_form B W mu hdB]
    have h := (abs_le.1 (hdiff v)).1
    show _ ≤ _ + r * (star v ⬝ᵥ v).re
    linarith
  rw [h1, h2, abs_le]
  constructor <;> linarith

theorem sp_isometry_le {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) : n ≤ d := by
  have h := Matrix.rank_conjTranspose_mul_self Q
  rw [hQ, Matrix.rank_one, Fintype.card_fin] at h
  exact h.le.trans (Matrix.rank_le_height Q)

/-- **Cauchy interlacing** for a compression, both halves: position `i` from the top, and
position `k` of `A` against position `i` of the compression counted from the bottom. -/
theorem sp_interlacing {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (hQA : (Qᴴ * A * Q).IsHermitian) :
    (∀ i, i < n → (eigs (Qᴴ * A * Q) hQA).getD i 0 ≤ (eigs A hA).getD i 0) ∧
    (∀ j, 1 ≤ j → j ≤ n →
      (eigs A hA).getD (d - j) 0 ≤ (eigs (Qᴴ * A * Q) hQA).getD (n - j) 0) := by
  have hnd := sp_isometry_le Q hQ
  obtain ⟨U, lam, hlam, hgA, -, hU, hdA⟩ := sp_diag A hA
  obtain ⟨W, mu, hmu, hgB, -, hW, hdB⟩ := sp_diag (Qᴴ * A * Q) hQA
  have hnorm : ∀ v : Fin n → ℂ,
      ∑ j, ‖(spCoord U j ∘ₗ Q.mulVecLin) v‖ ^ 2 = (star v ⬝ᵥ v).re := by
    intro v
    rw [← sp_isometry Q hQ v]
    exact sp_coord_norm U hU (Q *ᵥ v)
  have hform : ∀ v : Fin n → ℂ, ∑ j, mu j * ‖spCoord W j v‖ ^ 2 =
      ∑ j, lam j * ‖(spCoord U j ∘ₗ Q.mulVecLin) v‖ ^ 2 := by
    intro v
    rw [sp_coord_form _ W mu hdB v, sp_compress]
    exact (sp_coord_form A U lam hdA (Q *ᵥ v)).symm
  constructor
  · intro i hi
    have h1 : (eigs (Qᴴ * A * Q) hQA).getD i 0 = mu ⟨i, hi⟩ := hgB ⟨i, hi⟩
    have h2 : (eigs A hA).getD i 0 = lam ⟨i, hi.trans_le hnd⟩ := hgA ⟨i, hi.trans_le hnd⟩
    have h := sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord W)
      (fun j => spCoord U j ∘ₗ Q.mulVecLin) mu lam hmu hlam (fun v => (star v ⬝ᵥ v).re)
      sp_dot_pos (sp_coord_norm W hW) hnorm 0
      (fun v => by rw [zero_mul, add_zero]; exact (hform v).le)
      ⟨i, hi⟩ ⟨i, hi.trans_le hnd⟩ le_rfl
    rw [h1, h2]
    linarith
  · intro j hj hjn
    have hi : n - j < n := by omega
    have hk : d - j < d := by omega
    have h1 : (eigs (Qᴴ * A * Q) hQA).getD (n - j) 0 = mu ⟨n - j, hi⟩ := hgB ⟨n - j, hi⟩
    have h2 : (eigs A hA).getD (d - j) 0 = lam ⟨d - j, hk⟩ := hgA ⟨d - j, hk⟩
    have h := sp_compare_lower (Module.finrank_fin_fun ℂ) (spCoord W)
      (fun j => spCoord U j ∘ₗ Q.mulVecLin) mu lam hmu hlam (fun v => (star v ⬝ᵥ v).re)
      sp_dot_pos (sp_coord_norm W hW) hnorm 0
      (fun v => by rw [zero_mul, add_zero]; exact (hform v).ge)
      ⟨n - j, hi⟩ ⟨d - j, hk⟩ (by show n - j + (d - 1 - (d - j)) < n; omega)
    rw [h1, h2]
    linarith

theorem sp_getD_antitone {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (i j : ℕ) (hij : i ≤ j) (hj : j < d) :
    (eigs A hA).getD j 0 ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hget, -, -, -⟩ := sp_diag A hA
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hij.trans_lt hj⟩ := hget ⟨i, hij.trans_lt hj⟩
  have h2 : (eigs A hA).getD j 0 = lam ⟨j, hj⟩ := hget ⟨j, hj⟩
  rw [h1, h2]
  exact hlam (Fin.mk_le_mk.2 hij)

theorem sp_spread_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ) :
    0 ≤ spread A hA j := by
  unfold spread
  split_ifs with h
  · exact sub_nonneg.2 (sp_getD_antitone A hA (j - 1) (d - j) (by omega) (by omega))
  · exact le_rfl

theorem sp_spread_of_not {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ)
    (h : ¬ (1 ≤ j ∧ 2 * j ≤ d)) : spread A hA j = 0 := by
  unfold spread
  exact if_neg h

/-- Compression does not increase spreads (statement of `spread_compression`). -/
theorem spread_compression_proved {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (hQA : (Qᴴ * A * Q).IsHermitian) (j : ℕ) :
    spread (Qᴴ * A * Q) hQA j ≤ spread A hA j := by
  by_cases hj : 1 ≤ j ∧ 2 * j ≤ n
  · have hnd := sp_isometry_le Q hQ
    have hjd : 1 ≤ j ∧ 2 * j ≤ d := ⟨hj.1, hj.2.trans hnd⟩
    obtain ⟨htop, hbot⟩ := sp_interlacing A hA Q hQ hQA
    have h1 := htop (j - 1) (by omega)
    have h2 := hbot j hj.1 (by omega)
    unfold spread
    rw [if_pos hj, if_pos hjd]
    linarith
  · rw [sp_spread_of_not (Qᴴ * A * Q) hQA j hj]
    exact sp_spread_nonneg A hA j

/-! ## 6. The trace inequality `tr (A D) ≤ ∑ lamᵢ(A) lamᵢ(D)` -/

/-- Rearrangement for doubly stochastic weights, from Birkhoff's theorem. -/
theorem sp_rearrange {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin n)) (a δ : Fin n → ℝ) (ha : Antitone a) (hδ : Antitone δ) :
    ∑ i, ∑ j, a i * P i j * δ j ≤ ∑ i, a i * δ i := by
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have hent : ∀ i j, P i j = ∑ σ : Equiv.Perm (Fin n), w σ * (if j = σ i then (1 : ℝ) else 0) := by
    intro i j
    rw [← hw, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    have h := congrFun (PEquiv.toMatrix_toPEquiv_apply (α := ℝ) σ i) j
    rw [Pi.single_apply] at h
    exact h
  have hrow : ∀ i, ∑ j, a i * P i j * δ j = ∑ σ : Equiv.Perm (Fin n), w σ * (a i * δ (σ i)) := by
    intro i
    simp only [hent, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl]
      ring
    · intro j _ hj
      rw [if_neg hj]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hswap : ∑ i, ∑ j, a i * P i j * δ j =
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, a i * δ (σ i) := by
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
  have hle : ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, a i * δ (σ i) ≤
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, a i * δ i :=
    Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (ha.monovary hδ).sum_mul_comp_perm_le_sum_mul (hw0 σ)
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  rw [hswap]
  exact hle

theorem sp_row_sum {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (h : V * Vᴴ = 1) (i : Fin n) :
    ∑ j, ‖V i j‖ ^ 2 = 1 := by
  have h1 : (V * Vᴴ) i i = 1 := by rw [h, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h2 : ∀ j, V i j * Vᴴ j i = ((‖V i j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [conjTranspose_apply, mul_comm, sp_star_mul]
  rw [Finset.sum_congr rfl fun j _ => h2 j, ← Complex.ofReal_sum] at h1
  exact_mod_cast h1

theorem sp_unistochastic {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (h1 : V * Vᴴ = 1)
    (h2 : Vᴴ * V = 1) :
    (Matrix.of fun i j => ‖V i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => (sq_nonneg ‖V i j‖ : (0 : ℝ) ≤ ‖V i j‖ ^ 2), fun i => sp_row_sum V h1 i,
    fun j => ?_⟩
  have h3 : Vᴴ * (Vᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact h2
  have h4 := sp_row_sum Vᴴ h3 j
  simp only [conjTranspose_apply, norm_star] at h4
  exact h4

theorem sp_trace_entries {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (a δ : Fin n → ℝ) :
    (diagonal (fun i => (a i : ℂ)) * V * diagonal (fun i => (δ i : ℂ)) * Vᴴ).trace.re =
      ∑ i, ∑ j, a i * ‖V i j‖ ^ 2 * δ j := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  have h : (a i : ℂ) * V i j * (δ j : ℂ) * star (V i j) =
      ((a i * ‖V i j‖ ^ 2 * δ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← sp_star_mul]
    ring
  rw [h, Complex.ofReal_re]

/-- **Trace inequality** in diagonalised form. -/
theorem sp_trace_le {n : ℕ} (A D U W : Matrix (Fin n) (Fin n) ℂ) (a δ : Fin n → ℝ)
    (ha : Antitone a) (hδ : Antitone δ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (hA : A = U * diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hD : D = W * diagonal (fun i => (δ i : ℂ)) * Wᴴ) :
    (A * D).trace.re ≤ ∑ i, a i * δ i := by
  have hVs : (Uᴴ * W)ᴴ = Wᴴ * U := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hV1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = 1 := by
    rw [hVs, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW2, Matrix.one_mul, hU1]
  have hV2 : (Uᴴ * W)ᴴ * (Uᴴ * W) = 1 := by
    rw [hVs, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hW1]
  have htr : (A * D).trace = (diagonal (fun i => (a i : ℂ)) * (Uᴴ * W) *
      diagonal (fun i => (δ i : ℂ)) * (Uᴴ * W)ᴴ).trace := by
    have h1 : A * D = U * (diagonal (fun i => (a i : ℂ)) * Uᴴ * D) := by
      rw [hA]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, hD, hVs]
    simp only [Matrix.mul_assoc]
  rw [htr, sp_trace_entries]
  exact sp_rearrange _ (sp_unistochastic _ hV1 hV2) a δ ha hδ

/-- **Trace inequality** for the registry lists. -/
theorem sp_trace_le_eigs {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (hD : D.IsHermitian) : (A * D).trace.re ≤
      ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * (eigs D hD).getD i 0 := by
  obtain ⟨U, a, ha, hgA, hU1, hU2, hdA⟩ := sp_diag A hA
  obtain ⟨W, δ, hδ, hgD, hW1, hW2, hdD⟩ := sp_diag D hD
  rw [← Fin.sum_univ_eq_sum_range (fun i => (eigs A hA).getD i 0 * (eigs D hD).getD i 0) d]
  refine (sp_trace_le A D U W a δ ha hδ hU1 hU2 hW1 hW2 hdA hdD).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, hgD i]

theorem sp_trace_eq_eigs {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ) (hD : D.IsHermitian) :
    D.trace.re = ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 := by
  obtain ⟨W, δ, -, hgD, hW1, -, hdD⟩ := sp_diag D hD
  have h1 : D.trace = ∑ i, (δ i : ℂ) := by
    rw [hdD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul, trace_diagonal]
  rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re,
    ← Fin.sum_univ_eq_sum_range (fun i => (eigs D hD).getD i 0) d]
  exact Finset.sum_congr rfl fun i _ => (hgD i).symm

/-! ## 7. Lemma T

ROUTE CHANGE. Instead of majorisation: subtract the level `t = a (h - 1)` from `a`, which costs
nothing because the total of `δ` is 0, and bound each term. -/

theorem sp_sum_ite (d h : ℕ) (hd : h ≤ d) (X : ℕ → ℝ) :
    ∑ i ∈ Finset.range d, (if i < h then X i else 0) = ∑ i ∈ Finset.range h, X i := by
  rw [← Finset.sum_filter]
  have hs : (Finset.range d).filter (fun i => i < h) = Finset.range h := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]

theorem sp_level (d h : ℕ) (h2 : 2 * h ≤ d) (a δ tau : ℕ → ℝ)
    (ha : ∀ i j, i ≤ j → j < d → a j ≤ a i) (h0 : ∑ i ∈ Finset.range d, δ i = 0)
    (hpos : ∀ j, j < h → δ j ≤ tau j) (hneg : ∀ j, j < h → -tau j ≤ δ (d - 1 - j))
    (hpos0 : ∀ j, h ≤ j → j < d → δ j ≤ 0) (hneg0 : ∀ j, h ≤ j → j < d → 0 ≤ δ (d - 1 - j)) :
    ∑ i ∈ Finset.range d, a i * δ i ≤
      ∑ j ∈ Finset.range h, (a j - a (d - 1 - j)) * tau j := by
  obtain ⟨t, ht⟩ : ∃ t, t = a (h - 1) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun i => if i < h then (a i - t) * tau i else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ,
      G = fun j => if j < h then (t - a (d - 1 - j)) * tau j else 0 := ⟨_, rfl⟩
  have hterm : ∀ i ∈ Finset.range d, (a i - t) * δ i ≤ F i + G (d - 1 - i) := by
    intro i hi
    have hid : i < d := Finset.mem_range.1 hi
    have hrev : d - 1 - (d - 1 - i) = i := by omega
    by_cases h1 : i < h
    · have hF1 : F i = (a i - t) * tau i := by rw [hF]; exact if_pos h1
      have hG1 : G (d - 1 - i) = 0 := by
        rw [hG]
        exact if_neg (show ¬ d - 1 - i < h by omega)
      have hat : t ≤ a i := by
        rw [ht]
        exact ha i (h - 1) (by omega) (by omega)
      rw [hF1, hG1, add_zero]
      exact mul_le_mul_of_nonneg_left (hpos i h1) (sub_nonneg.2 hat)
    · have hF1 : F i = 0 := by rw [hF]; exact if_neg h1
      by_cases h3 : d - 1 - i < h
      · have hG1 : G (d - 1 - i) = (t - a i) * tau (d - 1 - i) := by
          rw [hG]
          show (if d - 1 - i < h then (t - a (d - 1 - (d - 1 - i))) * tau (d - 1 - i) else 0) = _
          rw [if_pos h3, hrev]
        have hat : a i ≤ t := by
          rw [ht]
          exact ha (h - 1) i (by omega) hid
        have hb := hneg (d - 1 - i) h3
        rw [hrev] at hb
        have hp := mul_nonneg (sub_nonneg.2 hat) (show 0 ≤ δ i + tau (d - 1 - i) by linarith)
        have he : (t - a i) * (δ i + tau (d - 1 - i)) =
            (t - a i) * tau (d - 1 - i) - (a i - t) * δ i := by ring
        rw [he] at hp
        rw [hF1, hG1]
        linarith
      · have hG1 : G (d - 1 - i) = 0 := by rw [hG]; exact if_neg h3
        have hb := hneg0 (d - 1 - i) (by omega) (by omega)
        rw [hrev] at hb
        have hz : δ i = 0 := le_antisymm (hpos0 i (by omega) hid) hb
        exact le_of_eq (by rw [hF1, hG1, hz]; ring)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect G d] at hsum
  have hFs : ∑ i ∈ Finset.range d, F i = ∑ i ∈ Finset.range h, (a i - t) * tau i := by
    rw [hF]
    exact sp_sum_ite d h (by omega) _
  have hGs : ∑ i ∈ Finset.range d, G i = ∑ i ∈ Finset.range h, (t - a (d - 1 - i)) * tau i := by
    rw [hG]
    exact sp_sum_ite d h (by omega) _
  rw [hFs, hGs, ← Finset.sum_add_distrib] at hsum
  have hL : ∑ i ∈ Finset.range d, (a i - t) * δ i = ∑ i ∈ Finset.range d, a i * δ i := by
    have h3 : ∑ i ∈ Finset.range d, (a i - t) * δ i =
        ∑ i ∈ Finset.range d, a i * δ i - t * ∑ i ∈ Finset.range d, δ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h0, mul_zero, sub_zero]
  have hR : ∑ i ∈ Finset.range h, ((a i - t) * tau i + (t - a (d - 1 - i)) * tau i) =
      ∑ j ∈ Finset.range h, (a j - a (d - 1 - j)) * tau j :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR] at hsum
  exact hsum

/-- **Lemma T** (statement of `lemmaT`). -/
theorem lemmaT_proved {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (hD : D.IsHermitian) (h : ℕ) (h2 : 2 * h ≤ d) (tau : ℕ → ℝ) (htau : Antitone tau)
    (htau0 : ∀ j, 0 ≤ tau j) (htr : D.trace = 0)
    (hpos : ∀ j, j < h → (eigs D hD).getD j 0 ≤ tau j)
    (hneg : ∀ j, j < h → -tau j ≤ (eigs D hD).getD (d - 1 - j) 0)
    (hpos0 : ∀ j, h ≤ j → j < d → (eigs D hD).getD j 0 ≤ 0)
    (hneg0 : ∀ j, h ≤ j → j < d → 0 ≤ (eigs D hD).getD (d - 1 - j) 0) :
    (A * D).trace.re ≤ ∑ j ∈ Finset.range h, spread A hA (j + 1) * tau j := by
  have h0 : ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 = 0 := by
    rw [← sp_trace_eq_eigs D hD, htr, Complex.zero_re]
  have hlev := sp_level d h h2 (fun i => (eigs A hA).getD i 0) (fun i => (eigs D hD).getD i 0) tau
    (fun i j hij hj => sp_getD_antitone A hA i j hij hj) h0 hpos hneg hpos0 hneg0
  refine (sp_trace_le_eigs A D hA hD).trans (hlev.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjh : j < h := Finset.mem_range.1 hj
  have hsp : spread A hA (j + 1) =
      (eigs A hA).getD j 0 - (eigs A hA).getD (d - 1 - j) 0 := by
    unfold spread
    rw [if_pos (show 1 ≤ j + 1 ∧ 2 * (j + 1) ≤ d by omega), Nat.add_sub_cancel,
      show d - (j + 1) = d - 1 - j by omega]
  rw [hsp]

/-! ## 8. Lemma A for k = 3 -/

section LemmaA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The quadratic form of `A`. -/
noncomputable def spQ (A : E →ₗ[ℂ] E) (x : E) : ℝ := (inner ℂ x (A x)).re

theorem spQ_neg (A : E →ₗ[ℂ] E) (x : E) : spQ (-A) x = -spQ A x := by
  unfold spQ
  rw [LinearMap.neg_apply, inner_neg_right, Complex.neg_re]

theorem spQ_smul (A : E →ₗ[ℂ] E) (r : ℝ) (x : E) : spQ A ((r : ℂ) • x) = r ^ 2 * spQ A x := by
  unfold spQ
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-- Normalising a vector keeps Rayleigh bounds. -/
theorem sp_normalise (x : E) (hx : x ≠ 0) :
    ∃ r : ℝ, ‖(r : ℂ) • x‖ = 1 ∧ ∀ (A : E →ₗ[ℂ] E) (α : ℝ), α * ‖x‖ ^ 2 ≤ spQ A x →
      α ≤ spQ A ((r : ℂ) • x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hne : ‖x‖ ≠ 0 := hn.ne'
  refine ⟨‖x‖⁻¹, ?_, fun A α h => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hne]
  · rw [spQ_smul]
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖⁻¹)
    have h3 : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ hne
    have h2 : ‖x‖⁻¹ ^ 2 * (α * ‖x‖ ^ 2) = α := by
      have h4 : ‖x‖⁻¹ ^ 2 * (α * ‖x‖ ^ 2) = α * (‖x‖⁻¹ * ‖x‖) ^ 2 := by
        rw [mul_pow]
        ring
      rw [h4, h3, one_pow, mul_one]
    rw [h2] at h1
    exact h1

variable [FiniteDimensional ℂ E]

theorem sp_span_eq {m : ℕ} (L : Submodule ℂ E) (hL : Module.finrank ℂ L = m) (u : Fin m → E)
    (hu : Orthonormal ℂ u) (hmem : ∀ j, u j ∈ L) : Submodule.span ℂ (Set.range u) = L := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact hmem j
  · rw [hL, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]

/-- A line with a Rayleigh lower bound. -/
theorem sp_basis_one (A : E →ₗ[ℂ] E) (L : Submodule ℂ E) (hL : Module.finrank ℂ L = 1) (α : ℝ)
    (h : ∀ x ∈ L, α * ‖x‖ ^ 2 ≤ spQ A x) :
    ∃ u : Fin 1 → E, Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = L ∧
      α ≤ ∑ j, spQ A (u j) := by
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hL
    omega
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨r, hr1, hr⟩ := sp_normalise x hx0
  have hu : Orthonormal ℂ (fun _ : Fin 1 => (r : ℂ) • x) :=
    ⟨fun _ => hr1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine ⟨fun _ => (r : ℂ) • x, hu,
    sp_span_eq L hL _ hu fun _ => L.smul_mem _ hxL, ?_⟩
  rw [Fin.sum_univ_one]
  exact hr A α (h x hxL)

/-- A plane with one good vector and a bound for all its vectors. -/
theorem sp_basis_two (A : E →ₗ[ℂ] E) (L : Submodule ℂ E) (hL : Module.finrank ℂ L = 2) (α β : ℝ)
    (x₁ : E) (hx₁ : x₁ ∈ L) (h0 : x₁ ≠ 0) (h1 : α * ‖x₁‖ ^ 2 ≤ spQ A x₁)
    (h : ∀ x ∈ L, β * ‖x‖ ^ 2 ≤ spQ A x) :
    ∃ u : Fin 2 → E, Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = L ∧
      α + β ≤ ∑ j, spQ A (u j) := by
  have hcard : Fintype.card (Fin 1) < Module.finrank ℂ L := by
    rw [hL, Fintype.card_fin]
    norm_num
  obtain ⟨y, hy0, hy⟩ := sp_exists_ne_zero
    (fun _ : Fin 1 => (innerₛₗ ℂ x₁) ∘ₗ L.subtype) hcard
  have hy1 : inner ℂ x₁ (y : E) = 0 := hy 0
  have hy2 : (y : E) ≠ 0 := fun h' => hy0 (Subtype.ext h')
  obtain ⟨r, hr1, hr⟩ := sp_normalise x₁ h0
  obtain ⟨s, hs1, hs⟩ := sp_normalise (y : E) hy2
  have h12 : inner ℂ ((r : ℂ) • x₁) ((s : ℂ) • (y : E)) = 0 := by
    rw [inner_smul_left, inner_smul_right, hy1, mul_zero, mul_zero]
  have h21 : inner ℂ ((s : ℂ) • (y : E)) ((r : ℂ) • x₁) = 0 := inner_eq_zero_symm.1 h12
  obtain ⟨u, hu0, hu1⟩ : ∃ u : Fin 2 → E, u 0 = (r : ℂ) • x₁ ∧ u 1 = (s : ℂ) • (y : E) :=
    ⟨![(r : ℂ) • x₁, (s : ℂ) • (y : E)], rfl, rfl⟩
  have hnorm : ∀ i, ‖u i‖ = 1 :=
    Fin.forall_fin_two.2 ⟨by rw [hu0]; exact hr1, by rw [hu1]; exact hs1⟩
  have horth : ∀ i j : Fin 2, i ≠ j → inner ℂ (u i) (u j) = 0 := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h' => absurd rfl h', fun _ => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h' => absurd rfl h'⟩⟩
    · rw [hu0, hu1]; exact h12
    · rw [hu0, hu1]; exact h21
  have hu : Orthonormal ℂ u := ⟨hnorm, fun i j hij => horth i j hij⟩
  have hmem : ∀ j, u j ∈ L :=
    Fin.forall_fin_two.2 ⟨by rw [hu0]; exact L.smul_mem _ hx₁, by rw [hu1]; exact L.smul_mem _ y.2⟩
  refine ⟨u, hu, sp_span_eq L hL u hu hmem, ?_⟩
  rw [Fin.sum_univ_two, hu0, hu1]
  exact add_le_add (hr A α h1) (hs A β (h y y.2))

/-- Conclusion of Lemma A for `m` vectors and a bound `s`. `U` is the source space. -/
def SpTransport (A J : E →ₗ[ℂ] E) (U : Submodule ℂ E) (m : ℕ) (s : ℝ) : Prop :=
  ∃ u w : Fin m → E, Orthonormal ℂ u ∧ Orthonormal ℂ w ∧ (∀ j, u j ∈ U) ∧
    (Submodule.span ℂ (Set.range u)).map J = Submodule.span ℂ (Set.range w) ∧
    s ≤ ∑ j, (spQ A (u j) - spQ A (w j))

/-- Assembly from bounds on `L` and on `J L`; the bound on `J L` is stated for `-A`. -/
theorem sp_assemble {m : ℕ} (A J : E →ₗ[ℂ] E) (U L : Submodule ℂ E) (hLU : L ≤ U) (p q : ℝ)
    (h1 : ∃ u : Fin m → E, Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = L ∧
      p ≤ ∑ j, spQ A (u j))
    (h2 : ∃ w : Fin m → E, Orthonormal ℂ w ∧ Submodule.span ℂ (Set.range w) = L.map J ∧
      -q ≤ ∑ j, spQ (-A) (w j)) :
    SpTransport A J U m (p - q) := by
  obtain ⟨u, hu, huL, hp⟩ := h1
  obtain ⟨w, hw, hwL, hq⟩ := h2
  refine ⟨u, w, hu, hw, fun j => hLU ?_, by rw [huL, hwL], ?_⟩
  · rw [← huL]
    exact Submodule.subset_span ⟨j, rfl⟩
  · have h3 : ∑ j, spQ (-A) (w j) = -∑ j, spQ A (w j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => spQ_neg A (w j)
    rw [h3] at hq
    rw [Finset.sum_sub_distrib]
    linarith

/-- A map that is injective on `L` preserves its dimension. -/
theorem sp_finrank_map (J : E →ₗ[ℂ] E) (L : Submodule ℂ E) (hinj : ∀ x ∈ L, J x = 0 → x = 0) :
    Module.finrank ℂ (L.map J) = Module.finrank ℂ L := by
  have h : Function.Injective (J.domRestrict L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hinj x x.2 hx)
  rw [← LinearMap.range_domRestrict L J, LinearMap.finrank_range_of_inj h]

/-- A map that does not lower the dimension of `U` is injective on `U`. -/
theorem sp_inj_of_finrank (J : E →ₗ[ℂ] E) (U : Submodule ℂ E)
    (h : Module.finrank ℂ (U.map J) = Module.finrank ℂ U) : ∀ x ∈ U, J x = 0 → x = 0 := by
  intro x hx hJx
  have h1 := LinearMap.finrank_range_add_finrank_ker (J.domRestrict U)
  rw [LinearMap.range_domRestrict, h] at h1
  have h2 : Module.finrank ℂ (LinearMap.ker (J.domRestrict U)) = 0 := by omega
  have h3 : LinearMap.ker (J.domRestrict U) = ⊥ := Submodule.finrank_eq_zero.1 h2
  have h4 : (⟨x, hx⟩ : U) ∈ LinearMap.ker (J.domRestrict U) := LinearMap.mem_ker.2 hJx
  rw [h3, Submodule.mem_bot] at h4
  exact congrArg Subtype.val h4

/-- Pairs: a plane `L ≤ U`, a good vector and a bound on each side. -/
theorem sp_pair (A J : E →ₗ[ℂ] E) (U L : Submodule ℂ E) (hLU : L ≤ U)
    (hinj : ∀ x ∈ U, J x = 0 → x = 0) (hL : Module.finrank ℂ L = 2) (a b a' b' : ℝ)
    (x₁ : E) (hx₁ : x₁ ∈ L) (hx0 : x₁ ≠ 0) (h1 : a * ‖x₁‖ ^ 2 ≤ spQ A x₁)
    (h2 : ∀ x ∈ L, b * ‖x‖ ^ 2 ≤ spQ A x)
    (y₁ : E) (hy₁ : y₁ ∈ L.map J) (hy0 : y₁ ≠ 0) (h3 : spQ A y₁ ≤ b' * ‖y₁‖ ^ 2)
    (h4 : ∀ y ∈ L.map J, spQ A y ≤ a' * ‖y‖ ^ 2) :
    SpTransport A J U 2 ((a - a') + (b - b')) := by
  have hW : Module.finrank ℂ (L.map J) = 2 :=
    (sp_finrank_map J L fun x hx => hinj x (hLU hx)).trans hL
  have h5 := sp_basis_two (-A) (L.map J) hW (-b') (-a') y₁ hy₁ hy0
    (by rw [spQ_neg, neg_mul]; exact neg_le_neg h3)
    (fun y hy => by rw [spQ_neg, neg_mul]; exact neg_le_neg (h4 y hy))
  have h6 := sp_assemble A J U L hLU (a + b) (b' + a')
    (sp_basis_two A L hL a b x₁ hx₁ hx0 h1 h2) (by rw [neg_add]; exact h5)
  have h7 : a + b - (b' + a') = (a - a') + (b - b') := by ring
  rw [h7] at h6
  exact h6

/-! ### Ritz coordinates -/

theorem sp_form_sum (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (lam : Fin 3 → ℝ)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0) (c : Fin 3 → ℂ) :
    inner ℂ (∑ i, c i • f i) (A (∑ i, c i • f i)) = ((∑ i, lam i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_sum, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_left, inner_smul_right, hfA, if_pos rfl, Complex.ofReal_mul,
      ← sp_star_mul, starRingEnd_apply]
    ring
  · intro j _ hj
    rw [map_smul, inner_smul_left, inner_smul_right, hfA, if_neg (Ne.symm hj), mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sp_ritz (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (hf : Orthonormal ℂ f) (lam : Fin 3 → ℝ)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (x : E) (hx : x ∈ Submodule.span ℂ (Set.range f)) :
    ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (f i) x‖ ^ 2 ∧
      spQ A x = ∑ i, lam i * ‖inner ℂ (f i) x‖ ^ 2 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  have hi : ∀ i, inner ℂ (f i) x = c i := by
    intro i
    rw [← hc]
    exact hf.inner_right_fintype c i
  simp only [hi]
  constructor
  · have hid : ∀ i j, inner ℂ (f i) ((LinearMap.id : E →ₗ[ℂ] E) (f j)) =
        if i = j then (((fun _ : Fin 3 => (1 : ℝ)) i : ℝ) : ℂ) else 0 := by
      intro i j
      show inner ℂ (f i) (f j) = if i = j then ((1 : ℝ) : ℂ) else 0
      rw [Complex.ofReal_one]
      exact orthonormal_iff_ite.1 hf i j
    have h := congrArg Complex.re (sp_form_sum LinearMap.id f (fun _ => 1) hid c)
    rw [hc, Complex.ofReal_re, LinearMap.id_apply] at h
    have h2 : ‖x‖ ^ 2 = (inner ℂ x x).re := norm_sq_eq_re_inner (𝕜 := ℂ) x
    rw [h2, h]
    exact Finset.sum_congr rfl fun i _ => one_mul _
  · have h := congrArg Complex.re (sp_form_sum A f lam hfA c)
    rw [hc, Complex.ofReal_re] at h
    exact h

theorem sp_ritz_lower (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (hf : Orthonormal ℂ f) (lam : Fin 3 → ℝ)
    (hlam : Antitone lam)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (i : Fin 3) (x : E) (hx : x ∈ Submodule.span ℂ (Set.range f))
    (hz : ∀ j, i < j → inner ℂ (f j) x = 0) : lam i * ‖x‖ ^ 2 ≤ spQ A x := by
  obtain ⟨h1, h2⟩ := sp_ritz A f hf lam hfA x hx
  rw [h1, h2]
  refine rayleigh_lower lam (fun j => ‖inner ℂ (f j) x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖inner ℂ (f j) x‖ ^ 2 = 0
  rw [hz j hj, norm_zero]
  norm_num

theorem sp_ritz_upper (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (hf : Orthonormal ℂ f) (lam : Fin 3 → ℝ)
    (hlam : Antitone lam)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (i : Fin 3) (x : E) (hx : x ∈ Submodule.span ℂ (Set.range f))
    (hz : ∀ j, j < i → inner ℂ (f j) x = 0) : spQ A x ≤ lam i * ‖x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := sp_ritz A f hf lam hfA x hx
  rw [h1, h2]
  refine rayleigh_upper lam (fun j => ‖inner ℂ (f j) x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖inner ℂ (f j) x‖ ^ 2 = 0
  rw [hz j hj, norm_zero]
  norm_num

/-! ### Planes -/

/-- The plane spanned by two members of an orthonormal triple. -/
theorem sp_plane (f : Fin 3 → E) (hf : Orthonormal ℂ f) (a b k : Fin 3) (hab : a ≠ b)
    (hka : k ≠ a) (hkb : k ≠ b) :
    ∃ L : Submodule ℂ E, Module.finrank ℂ L = 2 ∧ L ≤ Submodule.span ℂ (Set.range f) ∧
      f a ∈ L ∧ f b ∈ L ∧ ∀ x ∈ L, inner ℂ (f k) x = 0 := by
  have horth : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j hij => hf.2 hij
  obtain ⟨g, hg0, hg1⟩ : ∃ g : Fin 2 → Fin 3, g 0 = a ∧ g 1 = b := ⟨![a, b], rfl, rfl⟩
  have hinj : ∀ i j : Fin 2, g i = g j → i = j := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => rfl⟩⟩
    · rw [hg0, hg1] at h; exact absurd h hab
    · rw [hg0, hg1] at h; exact absurd h.symm hab
  have ho : Orthonormal ℂ (f ∘ g) := hf.comp g fun i j h => hinj i j h
  have hmem : ∀ i, f (g i) ∈ Submodule.span ℂ (Set.range (f ∘ g)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hk : ∀ i, inner ℂ (f k) (f (g i)) = 0 :=
    Fin.forall_fin_two.2 ⟨by rw [hg0]; exact horth k a hka, by rw [hg1]; exact horth k b hkb⟩
  refine ⟨Submodule.span ℂ (Set.range (f ∘ g)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨g i, rfl⟩
  · have h := hmem 0
    rw [hg0] at h
    exact h
  · have h := hmem 1
    rw [hg1] at h
    exact h
  · have hle : Submodule.span ℂ (Set.range (f ∘ g)) ≤ LinearMap.ker (innerₛₗ ℂ (f k)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.2 (hk i)
    intro x hx
    exact LinearMap.mem_ker.1 (hle hx)

/-- `transport_one_three` with the extra information that the plane stays inside `F₂ ⊔ G₃`. -/
theorem sp_transport_one_three (F₁ F₂ G₃ : Submodule ℂ E) (h12 : F₁ ≤ F₂)
    (hF₁ : Module.finrank ℂ F₁ = 1) (hF₂ : Module.finrank ℂ F₂ = 2)
    (hG₃ : Module.finrank ℂ G₃ = 1) :
    ∃ W : Submodule ℂ E, Module.finrank ℂ W = 2 ∧ F₁ ≤ W ∧ G₃ ≤ W ∧ W ≤ F₂ ⊔ G₃ := by
  by_cases hle : G₃ ≤ F₂
  · exact ⟨F₂, hF₂, h12, hle, le_sup_left⟩
  · refine ⟨F₁ ⊔ G₃, ?_, le_sup_left, le_sup_right, sup_le_sup_right h12 G₃⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq F₁ G₃
    have h2 : Module.finrank ℂ (F₁ ⊓ G₃ : Submodule ℂ E) = 0 := by
      by_contra hne
      have h3 : F₁ ⊓ G₃ = G₃ :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact hle (le_trans (le_of_eq h3.symm) (inf_le_left.trans h12))
    omega

/-! ### The index sets -/

theorem sp_fin3_lt_one : ∀ j : Fin 3, j < 1 → j = 0 := by decide

theorem sp_fin3_one_lt : ∀ j : Fin 3, 1 < j → j = 2 := by decide

theorem sp_fin3_not_two_lt : ∀ j : Fin 3, 2 < j → False := by decide

theorem sp_fin3_not_lt_zero : ∀ j : Fin 3, j < 0 → False := by decide

/-- One index. -/
theorem sp_case_one (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hU : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = 3)
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) (i : Fin 3) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 1 (lam i - mu i) := by
  have hcard : (Finset.Ioi i).card + (Finset.Iio i).card <
      Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := by
    rw [Fin.card_Ioi, Fin.card_Iio, hU]
    have hi := i.2
    omega
  obtain ⟨x, hx0, hx1, hx2⟩ := sp_exists_two
    (fun j => (innerₛₗ ℂ (f j)) ∘ₗ (Submodule.span ℂ (Set.range f)).subtype)
    (fun j => (innerₛₗ ℂ (f' j)) ∘ₗ J ∘ₗ (Submodule.span ℂ (Set.range f)).subtype) _ _ hcard
  have hv0 : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hc1 : ∀ j, i < j → inner ℂ (f j) (x : E) = 0 :=
    fun j hj => hx1 j (Finset.mem_Ioi.2 hj)
  have hc2 : ∀ j, j < i → inner ℂ (f' j) (J (x : E)) = 0 :=
    fun j hj => hx2 j (Finset.mem_Iio.2 hj)
  have hLU : Submodule.span ℂ {(x : E)} ≤ Submodule.span ℂ (Set.range f) := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact x.2
  have hL : Module.finrank ℂ (Submodule.span ℂ {(x : E)}) = 1 := finrank_span_singleton hv0
  have hW : Module.finrank ℂ ((Submodule.span ℂ {(x : E)}).map J) = 1 :=
    (sp_finrank_map J _ fun y hy => hinj y (hLU hy)).trans hL
  refine sp_assemble A J _ _ hLU (lam i) (mu i) (sp_basis_one A _ hL (lam i) ?_)
    (sp_basis_one (-A) _ hW (-mu i) ?_)
  · intro y hy
    refine sp_ritz_lower A f hf lam hlam hfA i y (hLU hy) fun j hj => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [inner_smul_right, hc1 j hj, mul_zero]
  · rintro _ ⟨z, hz, rfl⟩
    have hzU : J z ∈ Submodule.span ℂ (Set.range f') := by
      rw [← hJ]
      exact Submodule.mem_map_of_mem (hLU hz)
    rw [spQ_neg, neg_mul]
    refine neg_le_neg (sp_ritz_upper A f' hf' mu hmu hfA' i (J z) hzU fun j hj => ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul, inner_smul_right, hc2 j hj, mul_zero]

/-- A plane contains a nonzero vector orthogonal to a given one. -/
theorem sp_orth_in_plane (L : Submodule ℂ E) (hL : Module.finrank ℂ L = 2) (z : E) :
    ∃ x ∈ L, x ≠ 0 ∧ inner ℂ z x = 0 := by
  have hcard : Fintype.card (Fin 1) < Module.finrank ℂ L := by
    rw [hL, Fintype.card_fin]
    norm_num
  obtain ⟨y, hy0, hy⟩ := sp_exists_ne_zero
    (fun _ : Fin 1 => (innerₛₗ ℂ z) ∘ₗ L.subtype) hcard
  exact ⟨y, y.2, fun h => hy0 (Subtype.ext h), hy 0⟩

/-- Indices `{1, 2}` of the paper. -/
theorem sp_case_01 (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 2 ((lam 0 - mu 0) + (lam 1 - mu 1)) := by
  obtain ⟨L, hL, hLU, h0L, -, hperp⟩ :=
    sp_plane f hf 0 1 2 (by decide) (by decide) (by decide)
  have hW : Module.finrank ℂ (L.map J) = 2 :=
    (sp_finrank_map J L fun x hx => hinj x (hLU hx)).trans hL
  have hWU : L.map J ≤ Submodule.span ℂ (Set.range f') := by
    rw [← hJ]
    exact Submodule.map_mono hLU
  obtain ⟨y, hyW, hy0, hy⟩ := sp_orth_in_plane (L.map J) hW (f' 0)
  refine sp_pair A J _ L hLU hinj hL (lam 0) (lam 1) (mu 0) (mu 1) (f 0) h0L (hf.ne_zero 0)
    ?_ ?_ y hyW hy0 ?_ ?_
  · exact sp_ritz_lower A f hf lam hlam hfA 0 (f 0) (hLU h0L) fun j hj => hf.2 hj.ne'
  · intro x hx
    refine sp_ritz_lower A f hf lam hlam hfA 1 x (hLU hx) fun j hj => ?_
    rw [sp_fin3_one_lt j hj]
    exact hperp x hx
  · refine sp_ritz_upper A f' hf' mu hmu hfA' 1 y (hWU hyW) fun j hj => ?_
    rw [sp_fin3_lt_one j hj]
    exact hy
  · intro w hw
    exact sp_ritz_upper A f' hf' mu hmu hfA' 0 w (hWU hw)
      fun j hj => (sp_fin3_not_lt_zero j hj).elim

/-- Indices `{2, 3}` of the paper. -/
theorem sp_case_12 (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 2 ((lam 1 - mu 1) + (lam 2 - mu 2)) := by
  obtain ⟨W, hW, hWU, -, h2W, hperp⟩ :=
    sp_plane f' hf' 1 2 0 (by decide) (by decide) (by decide)
  obtain ⟨L, hLdef⟩ : ∃ L : Submodule ℂ E,
      L = Submodule.span ℂ (Set.range f) ⊓ W.comap J := ⟨_, rfl⟩
  have hLU : L ≤ Submodule.span ℂ (Set.range f) := by
    rw [hLdef]
    exact inf_le_left
  have hmap : L.map J = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span ℂ (Set.range f) ⊓ W.comap J := by
        rw [← hLdef]
        exact hx
      exact (Submodule.mem_inf.1 hx').2
    · intro y hy
      have hyU : y ∈ (Submodule.span ℂ (Set.range f)).map J := by
        rw [hJ]
        exact hWU hy
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 hyU
      refine Submodule.mem_map.2 ⟨x, ?_, hxy⟩
      rw [hLdef]
      refine Submodule.mem_inf.2 ⟨hx, Submodule.mem_comap.2 ?_⟩
      rw [hxy]
      exact hy
  have hL : Module.finrank ℂ L = 2 := by
    rw [← sp_finrank_map J L fun x hx => hinj x (hLU hx), hmap]
    exact hW
  obtain ⟨x, hxL, hx0, hx⟩ := sp_orth_in_plane L hL (f 2)
  refine sp_pair A J _ L hLU hinj hL (lam 1) (lam 2) (mu 1) (mu 2) x hxL hx0 ?_ ?_
    (f' 2) (by rw [hmap]; exact h2W) (hf'.ne_zero 2) ?_ ?_
  · refine sp_ritz_lower A f hf lam hlam hfA 1 x (hLU hxL) fun j hj => ?_
    rw [sp_fin3_one_lt j hj]
    exact hx
  · intro z hz
    exact sp_ritz_lower A f hf lam hlam hfA 2 z (hLU hz)
      fun j hj => (sp_fin3_not_two_lt j hj).elim
  · exact sp_ritz_upper A f' hf' mu hmu hfA' 2 (f' 2) (hWU h2W) fun j hj => hf'.2 hj.ne
  · intro w hw
    rw [hmap] at hw
    refine sp_ritz_upper A f' hf' mu hmu hfA' 1 w (hWU hw) fun j hj => ?_
    rw [sp_fin3_lt_one j hj]
    exact hperp w hw

/-- Indices `{1, 3}` of the paper. -/
theorem sp_case_02 (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 2 ((lam 0 - mu 0) + (lam 2 - mu 2)) := by
  have h2mem : f' 2 ∈ (Submodule.span ℂ (Set.range f)).map J := by
    rw [hJ]
    exact Submodule.subset_span ⟨2, rfl⟩
  obtain ⟨z, hzU, hz⟩ := Submodule.mem_map.1 h2mem
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact hf'.ne_zero 2 hz.symm
  obtain ⟨P, hP, hPU, h0P, -, -⟩ :=
    sp_plane f hf 0 1 2 (by decide) (by decide) (by decide)
  have hF₁P : Submodule.span ℂ {f 0} ≤ P := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact h0P
  have hG₃U : Submodule.span ℂ {z} ≤ Submodule.span ℂ (Set.range f) := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hzU
  obtain ⟨L, hL, h0L, hzL, hLle⟩ := sp_transport_one_three (Submodule.span ℂ {f 0}) P
    (Submodule.span ℂ {z}) hF₁P (finrank_span_singleton (hf.ne_zero 0)) hP
    (finrank_span_singleton hz0)
  have hLU : L ≤ Submodule.span ℂ (Set.range f) := hLle.trans (sup_le hPU hG₃U)
  have hf0 : f 0 ∈ L := h0L (Submodule.mem_span_singleton_self _)
  have hf2 : f' 2 ∈ L.map J := by
    rw [← hz]
    exact Submodule.mem_map_of_mem (hzL (Submodule.mem_span_singleton_self _))
  have hWU : L.map J ≤ Submodule.span ℂ (Set.range f') := by
    rw [← hJ]
    exact Submodule.map_mono hLU
  refine sp_pair A J _ L hLU hinj hL (lam 0) (lam 2) (mu 0) (mu 2) (f 0) hf0 (hf.ne_zero 0)
    ?_ ?_ (f' 2) hf2 (hf'.ne_zero 2) ?_ ?_
  · exact sp_ritz_lower A f hf lam hlam hfA 0 (f 0) (hLU hf0) fun j hj => hf.2 hj.ne'
  · intro x hx
    exact sp_ritz_lower A f hf lam hlam hfA 2 x (hLU hx)
      fun j hj => (sp_fin3_not_two_lt j hj).elim
  · exact sp_ritz_upper A f' hf' mu hmu hfA' 2 (f' 2) (hWU hf2) fun j hj => hf'.2 hj.ne
  · intro w hw
    exact sp_ritz_upper A f' hf' mu hmu hfA' 0 w (hWU hw)
      fun j hj => (sp_fin3_not_lt_zero j hj).elim

/-- All three indices: the Ritz bases themselves. -/
theorem sp_case_all (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f')) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 3 (∑ i, (lam i - mu i)) := by
  refine ⟨f, f', hf, hf', fun j => Submodule.subset_span ⟨j, rfl⟩, hJ, le_of_eq ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : spQ A (f i) = lam i := by
    unfold spQ
    rw [hfA, if_pos rfl, Complex.ofReal_re]
  have h2 : spQ A (f' i) = mu i := by
    unfold spQ
    rw [hfA', if_pos rfl, Complex.ofReal_re]
  rw [h1, h2]

/-- No index. -/
theorem sp_case_empty (A J : E →ₗ[ℂ] E) (U : Submodule ℂ E) : SpTransport A J U 0 0 := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, ?_, ?_⟩
  · simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.map_bot]
  · exact (Fin.sum_univ_zero _).ge

theorem sp_finset_cases : ∀ I : Finset (Fin 3), I = ∅ ∨ (∃ i, I = {i}) ∨ I = {0, 1} ∨
    I = {1, 2} ∨ I = {0, 2} ∨ I = Finset.univ := by
  decide

theorem sp_transport_cast (A J : E →ₗ[ℂ] E) (U : Submodule ℂ E) (m m' : ℕ) (s s' : ℝ)
    (hm : m = m') (hs : s = s') (h : SpTransport A J U m s) : SpTransport A J U m' s' := by
  subst hm
  subst hs
  exact h

end LemmaA

/-- **Lemma A, k = 3** (statement of `lemmaA_k3`). -/
theorem lemmaA_k3_proved {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric)
    (f f' : Fin 3 → E) (hf : Orthonormal ℂ f) (hf' : Orthonormal ℂ f')
    (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (I : Finset (Fin 3)) :
    ∃ u w : Fin I.card → E, Orthonormal ℂ u ∧ Orthonormal ℂ w ∧
      (∀ j, u j ∈ Submodule.span ℂ (Set.range f)) ∧
      (Submodule.span ℂ (Set.range u)).map J = Submodule.span ℂ (Set.range w) ∧
      ∑ i ∈ I, (lam i - mu i) ≤
        ∑ j, ((inner ℂ (u j) (A (u j))).re - (inner ℂ (w j) (A (w j))).re) := by
  have hU : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = 3 := by
    rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  have hU' : Module.finrank ℂ (Submodule.span ℂ (Set.range f')) = 3 := by
    rw [finrank_span_eq_card hf'.linearIndependent, Fintype.card_fin]
  have hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0 :=
    sp_inj_of_finrank J _ (by rw [hJ, hU, hU'])
  have key : SpTransport A J (Submodule.span ℂ (Set.range f)) I.card
      (∑ i ∈ I, (lam i - mu i)) := by
    rcases sp_finset_cases I with h | ⟨i, h⟩ | h | h | h | h
    · refine sp_transport_cast A J _ 0 _ 0 _ ?_ ?_ (sp_case_empty A J _)
      · rw [h, Finset.card_empty]
      · rw [h, Finset.sum_empty]
    · refine sp_transport_cast A J _ 1 _ (lam i - mu i) _ ?_ ?_
        (sp_case_one A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hU hinj i)
      · rw [h, Finset.card_singleton]
      · rw [h, Finset.sum_singleton]
    · refine sp_transport_cast A J _ 2 _ _ _ ?_ ?_
        (sp_case_01 A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hinj)
      · rw [h, Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide)]
      · rw [h, Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
    · refine sp_transport_cast A J _ 2 _ _ _ ?_ ?_
        (sp_case_12 A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hinj)
      · rw [h, Finset.card_pair (show (1 : Fin 3) ≠ 2 by decide)]
      · rw [h, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
    · refine sp_transport_cast A J _ 2 _ _ _ ?_ ?_
        (sp_case_02 A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hinj)
      · rw [h, Finset.card_pair (show (0 : Fin 3) ≠ 2 by decide)]
      · rw [h, Finset.sum_pair (show (0 : Fin 3) ≠ 2 by decide)]
    · refine sp_transport_cast A J _ 3 _ _ _ ?_ ?_
        (sp_case_all A f f' hf hf' lam mu hfA hfA' J hJ)
      · rw [h, Finset.card_univ, Fintype.card_fin]
      · rw [h]
  exact key

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.Spectral

section -- RitzK3.LinksA

/-
PARTIAL (k = 3 only). Compiles, no `sorry`.
Contents: LINK 1 (`reductionToSix_proved`) and step 5, the levels m = 1, 2
(`subsetBound_three_one_proved`, `subsetBound_three_two_proved`).
Helper names start with `lk`.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Real inner product, diagonal matrices -/

/-- Complex `d × k` matrices. -/
abbrev LkM (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ

/-- Real diagonal matrix, as a complex matrix. -/
abbrev lkD {ι : Type*} [DecidableEq ι] (c : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (c i : ℂ)

theorem lkD_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    lkD a * lkD b = lkD fun i => a i * b i := by
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => (Complex.ofReal_mul _ _).symm)

theorem lkD_star {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : (lkD a)ᴴ = lkD a := by
  rw [diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)

theorem lkD_herm {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : (lkD a).IsHermitian := lkD_star a

theorem lkD_one {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (h : ∀ i, a i = 1) : lkD a = 1 := by
  have h1 : (fun i => (a i : ℂ)) = fun _ => 1 := funext fun i => by rw [h i, Complex.ofReal_one]
  show diagonal (fun i => (a i : ℂ)) = 1
  rw [h1]
  exact diagonal_one

theorem lkD_app {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (i : ι) : lkD a i i = (a i : ℂ) :=
  diagonal_apply_eq _ _

theorem lkD_ne {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {i j : ι} (h : i ≠ j) : lkD a i j = 0 :=
  diagonal_apply_ne _ h

theorem lkD_neg {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : lkD (fun i => -a i) = -lkD a := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.neg_apply, lkD_app, lkD_app, Complex.ofReal_neg]
  · rw [Matrix.neg_apply, lkD_ne _ h, lkD_ne _ h, neg_zero]

/-- Real part of the complex inner product. -/
noncomputable def lkR {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℝ := (star v ⬝ᵥ w).re

/-- Squared norm. -/
noncomputable def lkN {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := lkR v v

section Vec

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem lkR_sum (v w : ι → ℂ) :
    lkR v w = ∑ i, ((v i).re * (w i).re + (v i).im * (w i).im) := by
  unfold lkR
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem lkN_sum (v : ι → ℂ) : lkN v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold lkN
  rw [lkR_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lkR_comm (v w : ι → ℂ) : lkR v w = lkR w v := by
  rw [lkR_sum, lkR_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lkN_nonneg (v : ι → ℂ) : 0 ≤ lkN v := by
  rw [lkN_sum]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem lkN_eq_zero (v : ι → ℂ) (h : lkN v ≤ 0) : v = 0 := by
  have h0 : ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) = 0 := by
    rw [← lkN_sum]
    exact le_antisymm h (lkN_nonneg v)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (by positivity : 0 ≤ (v i).re ^ 2 + (v i).im ^ 2))).1 h0
  funext i
  have h2 := h1 i (Finset.mem_univ i)
  have h3 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  have h4 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  exact Complex.ext h3 h4

theorem lkN_pos (v : ι → ℂ) (h : v ≠ 0) : 0 < lkN v := by
  by_contra hn
  exact h (lkN_eq_zero v (not_lt.1 hn))

theorem lkN_zero : lkN (0 : ι → ℂ) = 0 := by
  rw [lkN_sum]
  simp

theorem lkR_add (u v w : ι → ℂ) : lkR u (v + w) = lkR u v + lkR u w := by
  unfold lkR
  rw [dotProduct_add, Complex.add_re]

theorem lkR_sub (u v w : ι → ℂ) : lkR u (v - w) = lkR u v - lkR u w := by
  unfold lkR
  rw [dotProduct_sub, Complex.sub_re]

theorem lkR_neg (u v : ι → ℂ) : lkR u (-v) = -lkR u v := by
  unfold lkR
  rw [dotProduct_neg, Complex.neg_re]

theorem lkR_smul (r : ℝ) (u v : ι → ℂ) : lkR u ((r : ℂ) • v) = r * lkR u v := by
  unfold lkR
  rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem lkN_smul (r : ℝ) (v : ι → ℂ) : lkN ((r : ℂ) • v) = r ^ 2 * lkN v := by
  unfold lkN
  rw [lkR_smul, lkR_comm, lkR_smul]
  ring

theorem lkN_add (v w : ι → ℂ) : lkN (v + w) = lkN v + 2 * lkR v w + lkN w := by
  unfold lkN
  rw [lkR_add, lkR_comm (v + w) v, lkR_comm (v + w) w, lkR_add, lkR_add, lkR_comm w v]
  ring

theorem lkN_sub (v w : ι → ℂ) : lkN (v - w) = lkN v - 2 * lkR v w + lkN w := by
  unfold lkN
  rw [lkR_sub, lkR_comm (v - w) v, lkR_comm (v - w) w, lkR_sub, lkR_sub, lkR_comm w v]
  ring

theorem lkR_mulVec (M : Matrix ι κ ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    lkR v (M *ᵥ w) = lkR (Mᴴ *ᵥ v) w := by
  unfold lkR
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem lk_iso [DecidableEq κ] (P : Matrix ι κ ℂ) (hP : Pᴴ * P = 1) (v : κ → ℂ) :
    lkN (P *ᵥ v) = lkN v := by
  show lkR (P *ᵥ v) (P *ᵥ v) = lkR v v
  rw [lkR_mulVec, mulVec_mulVec, hP, one_mulVec]

theorem lk_bessel [DecidableEq κ] (P : Matrix ι κ ℂ) (hP : Pᴴ * P = 1) (v : ι → ℂ) :
    lkN (Pᴴ *ᵥ v) ≤ lkN v := by
  have h := lkN_nonneg (v - P *ᵥ (Pᴴ *ᵥ v))
  rw [lkN_sub, lkR_mulVec, lk_iso P hP] at h
  have h2 : lkR (Pᴴ *ᵥ v) (Pᴴ *ᵥ v) = lkN (Pᴴ *ᵥ v) := rfl
  rw [h2] at h
  linarith

theorem lk_gram (P : Matrix ι κ ℂ) (v : ι → ℂ) :
    lkR v ((P * Pᴴ) *ᵥ v) = lkN (Pᴴ *ᵥ v) := by
  rw [← mulVec_mulVec, lkR_mulVec]
  rfl

/-- Coordinate `a` of `M v`. -/
noncomputable def lkCo (M : Matrix ι κ ℂ) (a : ι) : (κ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj a ∘ₗ M.mulVecLin

theorem lkCo_apply (M : Matrix ι κ ℂ) (a : ι) (v : κ → ℂ) : lkCo M a v = (M *ᵥ v) a := rfl

theorem lk_ker_dim {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (φ : ι → E →ₗ[ℂ] ℂ) : Module.finrank ℂ E ≤
      Fintype.card ι + Module.finrank ℂ (LinearMap.ker (LinearMap.pi φ)) := by
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi φ)
  have h4 : Module.finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_pi ℂ
  have h3 : Module.finrank ℂ (LinearMap.range (LinearMap.pi φ)) ≤ Fintype.card ι := by
    rw [← h4]
    exact Submodule.finrank_le _
  omega

end Vec

/-! ## 2. Eigenvalue lists -/

theorem lk_eigs_congr {n : ℕ} {A B : LkM n n} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : eigs A hA = eigs B hB := by
  subst h
  rfl

theorem lk_spread_congr {n : ℕ} {A B : LkM n n} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (j : ℕ) : spread A hA j = spread B hB j := by
  subst h
  rfl

/-- Upper bound on eigenvalue number `i` from at most `i` linear constraints. -/
theorem lk_top_le {n : ℕ} {ι : Type*} [Fintype ι] (A : LkM n n) (hA : A.IsHermitian)
    (φ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ) (t : ℝ) (i : ℕ) (hi : i < n) (hc : Fintype.card ι ≤ i)
    (h : ∀ v, (∀ a, φ a v = 0) → lkR v (A *ᵥ v) ≤ t * lkN v) :
    (eigs A hA).getD i 0 ≤ t := by
  have h1 := lk_ker_dim φ
  rw [Module.finrank_fin_fun] at h1
  refine sp_courant_fischer_le A hA (LinearMap.ker (LinearMap.pi φ)) t i hi (by omega) ?_
  intro v hv
  have h0 : LinearMap.pi φ v = 0 := LinearMap.mem_ker.1 hv
  exact h v fun a => congrFun h0 a

/-- Comparison of two diagonalised matrices through their forms. -/
theorem lk_cmp {n : ℕ} (A B U W : LkM n n) (lam mu : Fin n → ℝ) (hlam : Antitone lam)
    (hmu : Antitone mu) (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) (hA : A = U * lkD lam * Uᴴ)
    (hB : B = W * lkD mu * Wᴴ) (h : ∀ v, lkR v (A *ᵥ v) ≤ lkR v (B *ᵥ v)) (i : Fin n) :
    lam i ≤ mu i := by
  have h1 := sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord U) (spCoord W) lam mu hlam hmu
    (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm U hU) (sp_coord_norm W hW) 0
    (fun v => by
      rw [sp_coord_form A U lam hA, sp_coord_form B W mu hB, zero_mul, add_zero]
      exact h v) i i le_rfl
  linarith

theorem lk_eigs_mono {n : ℕ} (A B : LkM n n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v, lkR v (A *ᵥ v) ≤ lkR v (B *ᵥ v)) (i : ℕ) (hi : i < n) :
    (eigs A hA).getD i 0 ≤ (eigs B hB).getD i 0 := by
  obtain ⟨U, lam, hlam, hgA, -, hU, hdA⟩ := sp_diag A hA
  obtain ⟨W, mu, hmu, hgB, -, hW, hdB⟩ := sp_diag B hB
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hgA ⟨i, hi⟩
  have h2 : (eigs B hB).getD i 0 = mu ⟨i, hi⟩ := hgB ⟨i, hi⟩
  rw [h1, h2]
  exact lk_cmp A B U W lam mu hlam hmu hU hW hdA hdB h ⟨i, hi⟩

/-- Any ordered diagonalisation shows the registry eigenvalues. -/
theorem lk_eigs_of_diag {n : ℕ} (A U : LkM n n) (hA : A.IsHermitian) (mu : Fin n → ℝ)
    (hmu : Antitone mu) (hU : U * Uᴴ = 1) (h : A = U * lkD mu * Uᴴ) (i : Fin n) :
    (eigs A hA).getD (i : ℕ) 0 = mu i := by
  obtain ⟨W, lam, hlam, hg, -, hW, hd⟩ := sp_diag A hA
  rw [hg i]
  exact le_antisymm (lk_cmp A A W U lam mu hlam hmu hW hU hd h (fun v => le_rfl) i)
    (lk_cmp A A U W mu lam hmu hlam hU hW h hd (fun v => le_rfl) i)

theorem lk_eigs_of_mono {n : ℕ} (A U : LkM n n) (hA : A.IsHermitian) (mu : Fin n → ℝ)
    (hmu : Monotone mu) (hU1 : Uᴴ * U = 1) (hU : U * Uᴴ = 1) (h : A = U * lkD mu * Uᴴ)
    (i : Fin n) : (eigs A hA).getD (i : ℕ) 0 = mu (Fin.rev i) := by
  obtain ⟨-, g2, g3⟩ := sp_diag_reindex A U mu Fin.revPerm hU1 hU h
  exact lk_eigs_of_diag A _ hA (fun j => mu (Fin.revPerm j))
    (fun a b hab => hmu (Fin.rev_le_rev.2 hab)) g2 g3 i

theorem lk_eigs_neg {n : ℕ} (A : LkM n n) (hA : A.IsHermitian) (hA' : (-A).IsHermitian) (i : ℕ)
    (hi : i < n) : (eigs (-A) hA').getD i 0 = -(eigs A hA).getD (n - 1 - i) 0 := by
  obtain ⟨U, lam, hlam, hg, hU1, hU2, hd⟩ := sp_diag A hA
  have hd' : -A = U * lkD (fun i => -lam i) * Uᴴ := by
    rw [lkD_neg, Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg hd
  have h1 := lk_eigs_of_mono (-A) U hA' (fun i => -lam i) (fun a b hab => neg_le_neg (hlam hab))
    hU1 hU2 hd' ⟨i, hi⟩
  have h2 := hg (Fin.rev ⟨i, hi⟩)
  have h3 : ((Fin.rev (⟨i, hi⟩ : Fin n) : Fin n) : ℕ) = n - 1 - i := by
    rw [Fin.val_rev]
    show n - (i + 1) = n - 1 - i
    omega
  rw [h3] at h2
  rw [h2]
  exact h1

/-- Lower bound on the eigenvalue number `i` from the bottom. -/
theorem lk_bot_ge {n : ℕ} {ι : Type*} [Fintype ι] (A : LkM n n) (hA : A.IsHermitian)
    (φ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ) (t : ℝ) (i : ℕ) (hi : i < n) (hc : Fintype.card ι ≤ i)
    (h : ∀ v, (∀ a, φ a v = 0) → t * lkN v ≤ lkR v (A *ᵥ v)) :
    t ≤ (eigs A hA).getD (n - 1 - i) 0 := by
  have h1 := lk_top_le (-A) hA.neg φ (-t) i hi hc fun v hv => by
    rw [neg_mulVec, lkR_neg, neg_mul]
    exact neg_le_neg (h v hv)
  rw [lk_eigs_neg A hA] at h1
  · linarith
  · exact hi

/-- Unitary change of basis. -/
theorem lk_eigs_unitary {n : ℕ} (B U : LkM n n) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hB : B.IsHermitian) (hB' : (Uᴴ * B * U).IsHermitian) (i : ℕ) (hi : i < n) :
    (eigs (Uᴴ * B * U) hB').getD i 0 = (eigs B hB).getD i 0 := by
  obtain ⟨W, lam, hlam, hg, hW1, hW2, hd⟩ := sp_diag B hB
  have h1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W, hW2, Matrix.one_mul, hU1]
  have h2 : Uᴴ * B * U = (Uᴴ * W) * lkD lam * (Uᴴ * W)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hd]
    simp only [Matrix.mul_assoc]
  have h3 := lk_eigs_of_diag _ (Uᴴ * W) hB' lam hlam h1 h2 ⟨i, hi⟩
  exact h3.trans (hg ⟨i, hi⟩).symm

theorem lk_eigs_diag_mono {n : ℕ} (mu : Fin n → ℝ) (hmu : Monotone mu) (h : (lkD mu).IsHermitian)
    (i : Fin n) : (eigs (lkD mu) h).getD (i : ℕ) 0 = mu (Fin.rev i) :=
  lk_eigs_of_mono (lkD mu) 1 h mu hmu (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]) i

/-! ## 3. Sines -/

theorem lk_sines_eq {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    sines X Y hM = ((eigs _ hM).reverse).map fun μ => Real.sqrt (1 - μ) := by
  unfold sines eigs
  rw [List.reverse_reverse]

theorem lk_list_rev (L : List ℝ) (f : ℝ → ℝ) (n j : ℕ) (hL : L.length = n) (hj : j < n) :
    ((L.reverse).map f).getD j 0 = f (L.getD (n - 1 - j) 0) := by
  subst hL
  have h1 : j < ((L.reverse).map f).length := by
    rw [List.length_map, List.length_reverse]
    exact hj
  have h2 : L.length - 1 - j < L.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_map,
    List.getElem_reverse]

theorem lk_sines_getD {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (j : ℕ) (hj : j < k) :
    (sines X Y hM).getD j 0 = Real.sqrt (1 - (eigs _ hM).getD (k - 1 - j) 0) := by
  rw [lk_sines_eq]
  exact lk_list_rev _ _ k j (eigs_length _ hM) hj

theorem lk_sines_nonneg {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (j : ℕ) (hj : j < k) : 0 ≤ (sines X Y hM).getD j 0 := by
  rw [lk_sines_getD X Y hM j hj]
  exact Real.sqrt_nonneg _

theorem lk_sines_congr {d e k : ℕ} (X Y : LkM d k) (X' Y' : LkM e k) (h : X'ᴴ * Y' = Xᴴ * Y)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hM' : ((X'ᴴ * Y')ᴴ * (X'ᴴ * Y')).IsHermitian) :
    sines X' Y' hM' = sines X Y hM := by
  rw [lk_sines_eq, lk_sines_eq, lk_eigs_congr (by rw [h]) hM' hM]

/-- Sines in principal bases. -/
theorem lk_sines_principal {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (j : Fin k) :
    (sines X Y hM).getD (j : ℕ) 0 = Real.sqrt (1 - c j ^ 2) := by
  have h1 : (Xᴴ * Y)ᴴ * (Xᴴ * Y) = lkD fun i => c i ^ 2 := by
    rw [hXY, lkD_star, lkD_mul]
    exact congrArg lkD (funext fun i => (sq (c i)).symm)
  have h2 : Monotone fun i => c i ^ 2 := fun a b hab => pow_le_pow_left₀ (hc0 a) (hc hab) 2
  have h3 := lk_eigs_diag_mono (fun i => c i ^ 2) h2 (lkD_herm _) (Fin.rev j)
  rw [Fin.rev_rev, Fin.val_rev] at h3
  rw [lk_sines_getD X Y hM j j.2, lk_eigs_congr h1 hM (lkD_herm _),
    show k - 1 - (j : ℕ) = k - ((j : ℕ) + 1) by omega, h3]

/-! ## 4. LINK 1: reduction to dimension 6 -/

/-- Columns of a unitary form an isometry. -/
theorem lk_isom_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (f : κ → ι) (hf : Function.Injective f) :
    (U.submatrix id f)ᴴ * U.submatrix id f = 1 := by
  ext i j
  have h1 : ((U.submatrix id f)ᴴ * U.submatrix id f) i j = (Uᴴ * U) (f i) (f j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h1, hU, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg f h)]
  · rw [if_neg h, if_neg fun h' => h (hf h')]

theorem lk_row_zero {ι : Type*} [Fintype ι] (w : ι → ℂ) (h : (∑ a, w a * star (w a)).re ≤ 0) :
    ∀ a, w a = 0 := by
  have h1 : lkN w = (∑ a, w a * star (w a)).re := by
    show (star w ⬝ᵥ w).re = _
    rw [dotProduct_comm]
    rfl
  have h2 := lkN_eq_zero w (h1.le.trans h)
  exact fun a => congrFun h2 a

/-- `card ι` vectors lie in the range of an isometry with `n ≥ card ι` columns. -/
theorem lk_compress {d n : ℕ} {ι : Type*} [Fintype ι] (W : Matrix (Fin d) ι ℂ)
    (hn : Fintype.card ι ≤ n) (hnd : n ≤ d) :
    ∃ Q : LkM d n, Qᴴ * Q = 1 ∧ Q * (Qᴴ * W) = W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnd
  have hH : (W * Wᴴ).IsHermitian := isHermitian_mul_conjTranspose_self W
  obtain ⟨U, lam, -, hg, hU1, hU2, hd⟩ := sp_diag (W * Wᴴ) hH
  have hlam : ∀ j : Fin (n + k), n ≤ (j : ℕ) → lam j ≤ 0 := by
    intro j hj
    rw [← hg j]
    refine lk_top_le _ hH (fun a : ι => lkCo Wᴴ a) 0 j j.2 (hn.trans hj) ?_
    intro v hv
    have h0 : Wᴴ *ᵥ v = 0 := funext fun a => hv a
    rw [lk_gram, h0, lkN_zero, zero_mul]
  have hrow : ∀ j : Fin (n + k), n ≤ (j : ℕ) → ∀ a, (Uᴴ * W) j a = 0 := by
    intro j hj
    have h1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = lkD lam := by
      have h2 : (Uᴴ * W) * (Uᴴ * W)ᴴ = Uᴴ * (W * Wᴴ) * U := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      have h3 : Uᴴ * (U * lkD lam * Uᴴ) * U = (Uᴴ * U) * lkD lam * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hd, h3, hU1, Matrix.one_mul, Matrix.mul_one]
    have h4 : ((Uᴴ * W) * (Uᴴ * W)ᴴ) j j = (lam j : ℂ) := by
      rw [h1]
      exact diagonal_apply_eq _ j
    rw [Matrix.mul_apply] at h4
    refine lk_row_zero (fun a => (Uᴴ * W) j a) ?_
    have h5 : (∑ a, (Uᴴ * W) j a * star ((Uᴴ * W) j a)) = (lam j : ℂ) := h4
    rw [h5, Complex.ofReal_re]
    exact hlam j hj
  refine ⟨U.submatrix id (Fin.castAdd k), lk_isom_sub U hU1 _ (Fin.castAdd_injective n k), ?_⟩
  ext i a
  have h1 : W i a = (U * (Uᴴ * W)) i a := by
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [h1, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have h2 : ∑ j : Fin k, U i (Fin.natAdd n j) * (Uᴴ * W) (Fin.natAdd n j) a = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hrow (Fin.natAdd n j) (Nat.le_add_right n (j : ℕ)) a, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ((U.submatrix id (Fin.castAdd k))ᴴ * W) j a = (Uᴴ * W) (Fin.castAdd k j) a := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h3]
  rfl

/-- Two families at once. -/
theorem lk_compress_two {d n p q : ℕ} (X : LkM d p) (Y : LkM d q) (hn : p + q ≤ n)
    (hnd : n ≤ d) :
    ∃ Q : LkM d n, Qᴴ * Q = 1 ∧ Q * (Qᴴ * X) = X ∧ Q * (Qᴴ * Y) = Y := by
  obtain ⟨Q, hQ, h⟩ := lk_compress (n := n) (fromCols X Y)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hn) hnd
  refine ⟨Q, hQ, ?_, ?_⟩
  · ext i a
    have h1 := congrFun (congrFun h i) (Sum.inl a)
    rw [Matrix.mul_apply] at h1 ⊢
    exact h1
  · ext i a
    have h1 := congrFun (congrFun h i) (Sum.inr a)
    rw [Matrix.mul_apply] at h1 ⊢
    exact h1

/-- Data compressed to a space that contains the frames are unchanged. -/
theorem lk_compress_form {d n p q : ℕ} (A : LkM d d) (Q : LkM d n) (X : LkM d p) (Y : LkM d q)
    (hX : Q * (Qᴴ * X) = X) (hY : Q * (Qᴴ * Y) = Y) :
    (Qᴴ * X)ᴴ * (Qᴴ * A * Q) * (Qᴴ * Y) = Xᴴ * A * Y := by
  have h : (Qᴴ * X)ᴴ * (Qᴴ * A * Q) * (Qᴴ * Y) = (Q * (Qᴴ * X))ᴴ * A * (Q * (Qᴴ * Y)) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h, hX, hY]

theorem lk_compress_gram {d n p q : ℕ} (Q : LkM d n) (X : LkM d p) (Y : LkM d q)
    (hY : Q * (Qᴴ * Y) = Y) : (Qᴴ * X)ᴴ * (Qᴴ * Y) = Xᴴ * Y := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hY]

/-- The padding `Q A Q* + mu (1 - Q Q*)`. -/
noncomputable def lkPad {D r : ℕ} (Q : LkM D r) (A : LkM r r) (mu : ℝ) : LkM D D :=
  Q * A * Qᴴ + (mu : ℂ) • (1 - Q * Qᴴ)

theorem lkPad_neg {D r : ℕ} (Q : LkM D r) (A : LkM r r) (mu : ℝ) :
    lkPad Q (-A) (-mu) = -lkPad Q A mu := by
  unfold lkPad
  rw [Matrix.mul_neg, Matrix.neg_mul, Complex.ofReal_neg, neg_smul, neg_add]

theorem lkPad_herm {D r : ℕ} (Q : LkM D r) (A : LkM r r) (hA : A.IsHermitian) (mu : ℝ) :
    (lkPad Q A mu).IsHermitian := by
  have h1 : (Q * A * Qᴴ)ᴴ = Q * A * Qᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have h2 : (Q * Qᴴ)ᴴ = Q * Qᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  show (lkPad Q A mu)ᴴ = lkPad Q A mu
  unfold lkPad
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, h1, h2]
  congr 2
  exact Complex.conj_ofReal mu

theorem lkPad_compress {D r : ℕ} (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r) (mu : ℝ) :
    Qᴴ * lkPad Q A mu * Q = A := by
  unfold lkPad
  have h1 : Qᴴ * (Q * A * Qᴴ) * Q = (Qᴴ * Q) * A * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
  have h2 : Qᴴ * (1 - Q * Qᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, h2, smul_zero, Matrix.zero_mul, add_zero,
    h1, hQ, Matrix.one_mul, Matrix.mul_one]

theorem lkPad_form {D r : ℕ} (Q : LkM D r) (A : LkM r r) (mu : ℝ) (v : Fin D → ℂ) :
    lkR v (lkPad Q A mu *ᵥ v) =
      lkR (Qᴴ *ᵥ v) (A *ᵥ (Qᴴ *ᵥ v)) + mu * (lkN v - lkN (Qᴴ *ᵥ v)) := by
  unfold lkPad
  rw [add_mulVec, lkR_add, smul_mulVec, lkR_smul, sub_mulVec, lkR_sub, one_mulVec, lk_gram,
    ← mulVec_mulVec, ← mulVec_mulVec, lkR_mulVec]
  rfl

/-- Padding below an eigenvalue does not raise it. -/
theorem lk_pad_top {D r : ℕ} (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r) (hA : A.IsHermitian)
    (mu : ℝ) (hP : (lkPad Q A mu).IsHermitian) (i : ℕ) (hi : i < r)
    (hmu : mu ≤ (eigs A hA).getD i 0) :
    (eigs (lkPad Q A mu) hP).getD i 0 ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hg, -, hU, hd⟩ := sp_diag A hA
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hg ⟨i, hi⟩
  rw [h1] at hmu ⊢
  refine lk_top_le _ hP (fun a : Fin i => lkCo (Uᴴ * Qᴴ) ⟨a, a.2.trans hi⟩) _ i
    (hi.trans_le (sp_isometry_le Q hQ)) (by rw [Fintype.card_fin]) ?_
  intro v hv
  have h2 := sp_window_upper (spCoord U) lam hlam (Qᴴ *ᵥ v) ⟨i, hi⟩ (by
    intro j hj
    have hji : (j : ℕ) < i := Fin.lt_def.1 (Finset.mem_Iio.1 hj)
    have h3 : ((Uᴴ * Qᴴ) *ᵥ v) j = 0 := hv ⟨j, hji⟩
    rw [← mulVec_mulVec] at h3
    exact h3)
  rw [sp_coord_norm U hU, sp_coord_form A U lam hd] at h2
  have h4 : lkR (Qᴴ *ᵥ v) (A *ᵥ (Qᴴ *ᵥ v)) ≤ lam ⟨i, hi⟩ * lkN (Qᴴ *ᵥ v) := h2
  have h5 := mul_le_mul_of_nonneg_right hmu (sub_nonneg.2 (lk_bessel Q hQ v))
  rw [lkPad_form]
  linarith

theorem lk_pad_bot {D r : ℕ} (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r) (hA : A.IsHermitian)
    (mu : ℝ) (hP : (lkPad Q A mu).IsHermitian) (i : ℕ) (hi : i < r)
    (hmu : (eigs A hA).getD (r - 1 - i) 0 ≤ mu) :
    (eigs A hA).getD (r - 1 - i) 0 ≤ (eigs (lkPad Q A mu) hP).getD (D - 1 - i) 0 := by
  have hD := sp_isometry_le Q hQ
  have hP' : (lkPad Q (-A) (-mu)).IsHermitian := lkPad_herm Q (-A) hA.neg (-mu)
  have h1 := lk_pad_top Q hQ (-A) hA.neg (-mu) hP' i hi (by
    rw [lk_eigs_neg A hA _ i hi]
    exact neg_le_neg hmu)
  rw [lk_eigs_neg A hA _ i hi, lk_eigs_congr (lkPad_neg Q A mu) hP' hP.neg,
    lk_eigs_neg (lkPad Q A mu) hP _ i (hi.trans_le hD)] at h1
  linarith

/-- **Padding at the median does not increase spreads.** -/
theorem lk_pad_spread {D r : ℕ} (hr : 0 < r) (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r)
    (hA : A.IsHermitian) (hP : (lkPad Q A ((eigs A hA).getD (r / 2) 0)).IsHermitian) (j : ℕ) :
    spread _ hP j ≤ spread A hA j := by
  have hD := sp_isometry_le Q hQ
  by_cases hj : 1 ≤ j ∧ 2 * j ≤ D
  · by_cases hjr : 2 * j ≤ r
    · have h1 := lk_pad_top Q hQ A hA _ hP (j - 1) (by omega)
        (sp_getD_antitone A hA (j - 1) (r / 2) (by omega) (by omega))
      have h2 := lk_pad_bot Q hQ A hA _ hP (j - 1) (by omega)
        (sp_getD_antitone A hA (r / 2) (r - 1 - (j - 1)) (by omega) (by omega))
      rw [show r - 1 - (j - 1) = r - j by omega, show D - 1 - (j - 1) = D - j by omega] at h2
      unfold spread
      rw [if_pos hj, if_pos ⟨hj.1, hjr⟩]
      linarith
    · have h1 := lk_pad_top Q hQ A hA _ hP (r / 2) (by omega) le_rfl
      have h2 := lk_pad_bot Q hQ A hA _ hP (r - 1 - r / 2) (by omega)
        (by rw [show r - 1 - (r - 1 - r / 2) = r / 2 by omega])
      rw [show r - 1 - (r - 1 - r / 2) = r / 2 by omega,
        show D - 1 - (r - 1 - r / 2) = D - r + r / 2 by omega] at h2
      have h3 := sp_getD_antitone _ hP (r / 2) (j - 1) (by omega) (by omega)
      have h4 := sp_getD_antitone _ hP (D - j) (D - r + r / 2) (by omega) (by omega)
      rw [sp_spread_of_not A hA j (by omega)]
      unfold spread
      rw [if_pos hj]
      linarith
  · rw [sp_spread_of_not _ hP j hj]
    exact sp_spread_nonneg A hA j

/-- Transfer of the total bound between two sets of data with the same Ritz data. -/
theorem lk_transfer {d e : ℕ} (L : ℝ) (hL : 0 ≤ L) (hT : TotalBound e L)
    (A : LkM d d) (X Y : LkM d 3) (A' : LkM e e) (X' Y' : LkM e 3)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hA' : A'.IsHermitian)
    (hXX : X'ᴴ * X' = 1) (hYY : Y'ᴴ * Y' = 1) (h1 : X'ᴴ * A' * X' = Xᴴ * A * X)
    (h2 : Y'ᴴ * A' * Y' = Yᴴ * A * Y) (h3 : X'ᴴ * Y' = Xᴴ * Y)
    (hs : ∀ j, spread A' hA' j ≤ spread A hA j) :
    total A X Y hX hY ≤ L * bound A X Y hA hM := by
  have hX' := isHermitian_conjTranspose_mul_mul X' hA'
  have hY' := isHermitian_conjTranspose_mul_mul Y' hA'
  have hM' := isHermitian_conjTranspose_mul_self (X'ᴴ * Y')
  have h := hT A' X' Y' hA' hX' hY' hM' hXX hYY
  have ht : total A' X' Y' hX' hY' = total A X Y hX hY := by
    unfold total
    rw [lk_eigs_congr h1 hX' hX, lk_eigs_congr h2 hY' hY]
  have hb : bound A' X' Y' hA' hM' ≤ bound A X Y hA hM := by
    unfold bound
    rw [lk_sines_congr X Y X' Y' h3 hM hM']
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hs (j + 1))
      (lk_sines_nonneg X Y hM j (Finset.mem_range.1 hj))
  rw [ht] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb hL)

/-- **LINK 1**, with any nonnegative constant. -/
theorem lk_reduction (L : ℝ) (hL : 0 ≤ L) (h6 : TotalBound 6 L) (d : ℕ) : TotalBound d L := by
  intro A X Y hA hX hY hM hXX hYY
  rcases le_total 6 d with hd | hd
  · obtain ⟨Q, hQ, hQX, hQY⟩ := lk_compress_two (n := 6) X Y (by norm_num) hd
    have hA' := isHermitian_conjTranspose_mul_mul Q hA
    exact lk_transfer L hL h6 A X Y (Qᴴ * A * Q) (Qᴴ * X) (Qᴴ * Y) hA hX hY hM hA'
      ((lk_compress_gram Q X X hQX).trans hXX) ((lk_compress_gram Q Y Y hQY).trans hYY)
      (lk_compress_form A Q X X hQX hQX) (lk_compress_form A Q Y Y hQY hQY)
      (lk_compress_gram Q X Y hQY) (fun j => spread_compression_proved A hA Q hQ hA' j)
  · have h3 := three_le_of_isometry X hXX
    obtain ⟨Q, hQ⟩ : ∃ Q : LkM 6 d, Qᴴ * Q = 1 :=
      ⟨_, lk_isom_sub (1 : LkM 6 6) (by rw [conjTranspose_one, Matrix.one_mul]) (Fin.castLE hd)
        (Fin.castLE_injective hd)⟩
    have hP := lkPad_herm Q A hA ((eigs A hA).getD (d / 2) 0)
    have hg : ∀ {p q : ℕ} (Z : LkM d p) (W : LkM d q), (Q * Z)ᴴ * (Q * W) = Zᴴ * W := by
      intro p q Z W
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
    have hf : ∀ Z : LkM d 3, (Q * Z)ᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * (Q * Z) =
        Zᴴ * A * Z := by
      intro Z
      have h1 : (Q * Z)ᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * (Q * Z) =
          Zᴴ * (Qᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * Q) * Z := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [h1, lkPad_compress Q hQ]
    exact lk_transfer L hL h6 A X Y _ (Q * X) (Q * Y) hA hX hY hM hP ((hg X X).trans hXX)
      ((hg Y Y).trans hYY) (hf X) (hf Y) (hg X Y)
      (fun j => lk_pad_spread (by omega) Q hQ A hA hP j)

/-- **LINK 1** (statement `ReductionToSix`). -/
theorem reductionToSix_proved : ReductionToSix :=
  fun h d => lk_reduction 1 zero_le_one h d


/-! ## 5. Matrices as families in Euclidean space, singular values -/

/-- Column `j` of `F` as a vector of Euclidean space. -/
noncomputable def lkVec {ι κ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (j : κ) :
    EuclideanSpace ℂ ι := WithLp.toLp 2 fun s => F s j

/-- The matrix whose columns are the given vectors. -/
noncomputable def lkMat {ι κ : Type*} [Fintype ι] (u : κ → EuclideanSpace ℂ ι) :
    Matrix ι κ ℂ := Matrix.of fun s j => (u j).ofLp s

theorem lkVec_mat {ι κ : Type*} [Fintype ι] (u : κ → EuclideanSpace ℂ ι) :
    lkVec (lkMat u) = u := rfl

theorem lk_inner_vec {ι κ μ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (G : Matrix ι μ ℂ) (i : κ)
    (j : μ) : inner ℂ (lkVec F i) (lkVec G j) = (Fᴴ * G) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.mul_apply]
  rfl

theorem lk_orth {ι κ : Type*} [Fintype ι] [DecidableEq κ] (F : Matrix ι κ ℂ) :
    Orthonormal ℂ (lkVec F) ↔ Fᴴ * F = 1 := by
  constructor
  · intro h
    ext i j
    have h1 := orthonormal_iff_ite.1 h i j
    rw [lk_inner_vec] at h1
    rw [h1, Matrix.one_apply]
  · intro h
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [lk_inner_vec, h, Matrix.one_apply]

/-- Squared norm of a column. -/
theorem lk_col {ι κ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (j : κ) :
    lkN (fun s => F s j) = ((Fᴴ * F) j j).re := by
  rw [Matrix.mul_apply]
  rfl

theorem lk_svd {n : ℕ} (M : LkM n n) : ∃ (U V : LkM n n) (c : Fin n → ℝ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Monotone c ∧ (∀ i, 0 ≤ c i) ∧
      Uᴴ * M * V = lkD c := by
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  obtain ⟨V, lam, hlam, -, hV1, hV2, hd⟩ := sp_diag (-(Mᴴ * M)) hH.neg
  have hG : (M * V)ᴴ * (M * V) = lkD fun i => -lam i := by
    have h1 : (M * V)ᴴ * (M * V) = -(Vᴴ * (-(Mᴴ * M)) * V) := by
      rw [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      simp only [Matrix.mul_assoc]
    have h2 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hd, h2, hV1, Matrix.one_mul, Matrix.mul_one, lkD_neg]
  have hcol : ∀ j, lkN (fun s => (M * V) s j) = -lam j := by
    intro j
    have h1 : ((M * V)ᴴ * (M * V)) j j = ((-lam j : ℝ) : ℂ) := by
      rw [hG]
      exact diagonal_apply_eq _ j
    rw [lk_col, h1, Complex.ofReal_re]
  have hneg : ∀ j, 0 ≤ -lam j := fun j => by
    rw [← hcol j]
    exact lkN_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ j, c j = Real.sqrt (-lam j) := ⟨_, fun j => rfl⟩
  have hc2 : ∀ j, c j ^ 2 = -lam j := fun j => by rw [hc j, Real.sq_sqrt (hneg j)]
  have hF : (M * V * lkD fun j => (c j)⁻¹)ᴴ * (M * V * lkD fun j => (c j)⁻¹) =
      lkD fun j => (c j)⁻¹ * -lam j * (c j)⁻¹ := by
    have h1 : (M * V * lkD fun j => (c j)⁻¹)ᴴ * (M * V * lkD fun j => (c j)⁻¹) =
        (lkD fun j => (c j)⁻¹) * ((M * V)ᴴ * (M * V)) * lkD fun j => (c j)⁻¹ := by
      rw [conjTranspose_mul (M * V), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hG, lkD_mul, lkD_mul]
  have horth : Orthonormal ℂ ((({j | c j ≠ 0} : Set (Fin n))).domRestrict
      (lkVec (M * V * lkD fun j => (c j)⁻¹))) := by
    classical
    refine orthonormal_iff_ite.2 fun i j => ?_
    have h1 := lk_inner_vec (M * V * lkD fun j => (c j)⁻¹) (M * V * lkD fun j => (c j)⁻¹)
      (i : Fin n) (j : Fin n)
    rw [hF] at h1
    refine h1.trans ?_
    by_cases hij : i = j
    · subst hij
      have h2 : c i ≠ 0 := i.2
      have h3 : (c i)⁻¹ * -lam i * (c i)⁻¹ = 1 := by
        rw [← hc2]
        field_simp
      rw [if_pos rfl, lkD_app, h3, Complex.ofReal_one]
    · rw [if_neg hij, lkD_ne _ fun h => hij (Subtype.ext h)]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n))
  have hU1 : (lkMat b)ᴴ * lkMat b = 1 := (lk_orth (lkMat b)).1 b.orthonormal
  have hU2 : lkMat b * (lkMat b)ᴴ = 1 := mul_eq_one_comm.1 hU1
  have hkey : M * V = lkMat b * lkD c := by
    ext s j
    rw [mul_diagonal]
    by_cases h0 : c j = 0
    · have h1 : lkN (fun s => (M * V) s j) ≤ 0 := by
        rw [hcol j, ← hc2 j, h0]
        norm_num
      have h2 := congrFun (lkN_eq_zero _ h1) s
      rw [h0, Complex.ofReal_zero, mul_zero]
      exact h2
    · have h1 : b j = lkVec (M * V * lkD fun j => (c j)⁻¹) j := hb j h0
      have h2 : lkMat b s j = (M * V * lkD fun j => (c j)⁻¹) s j := by
        show (b j).ofLp s = _
        rw [h1]
        rfl
      rw [h2, mul_diagonal, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0,
        Complex.ofReal_one, mul_one]
  refine ⟨lkMat b, V, c, hU1, hU2, hV1, hV2, ?_, fun i => ?_, ?_⟩
  · intro i j hij
    rw [hc i, hc j]
    exact Real.sqrt_le_sqrt (neg_le_neg (hlam hij))
  · rw [hc i]
    exact Real.sqrt_nonneg _
  · rw [Matrix.mul_assoc, hkey, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

theorem lk_cos_symm {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (h : Xᴴ * Y = lkD c) :
    Yᴴ * X = lkD c := by
  have h1 := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, lkD_star] at h1
  exact h1

/-- `(X - Y)* (X - Y) = 2 - 2 C`. -/
theorem lk_diff_gram {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) :
    (X - Y)ᴴ * (X - Y) = lkD fun i => 2 - 2 * c i := by
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hX, hY, h,
    lk_cos_symm X Y c h]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq]
    push_cast
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, diagonal_apply_ne _ hij]
    ring

theorem lk_cos_le {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) (i : Fin k) : c i ≤ 1 := by
  have h1 := lkN_nonneg fun s => (X - Y) s i
  have h2 : ((X - Y)ᴴ * (X - Y)) i i = ((2 - 2 * c i : ℝ) : ℂ) := by
    rw [lk_diff_gram X Y c hX hY h]
    exact diagonal_apply_eq _ i
  rw [lk_col, h2, Complex.ofReal_re] at h1
  linarith

/-- **Principal bases.** -/
theorem lk_principal {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    ∃ (X' Y' : LkM d 3) (c : Fin 3 → ℝ), X'ᴴ * X' = 1 ∧ Y'ᴴ * Y' = 1 ∧ X'ᴴ * Y' = lkD c ∧
      Monotone c ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧
      (∀ (A : LkM d d), A.IsHermitian → ∀ (h1 : (X'ᴴ * A * X').IsHermitian)
        (h2 : (Xᴴ * A * X).IsHermitian) (i : ℕ), i < 3 →
        (eigs _ h1).getD i 0 = (eigs _ h2).getD i 0) ∧
      (∀ (A : LkM d d), A.IsHermitian → ∀ (h1 : (Y'ᴴ * A * Y').IsHermitian)
        (h2 : (Yᴴ * A * Y).IsHermitian) (i : ℕ), i < 3 →
        (eigs _ h1).getD i 0 = (eigs _ h2).getD i 0) ∧
      ∀ (h1 : ((X'ᴴ * Y')ᴴ * (X'ᴴ * Y')).IsHermitian) (h2 : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
        (j : ℕ), j < 3 → (sines X' Y' h1).getD j 0 = (sines X Y h2).getD j 0 := by
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hc, hc0, hd⟩ := lk_svd (Xᴴ * Y)
  have hiso : ∀ (Z : LkM d 3) (W : LkM 3 3), Zᴴ * Z = 1 → Wᴴ * W = 1 →
      (Z * W)ᴴ * (Z * W) = 1 := by
    intro Z W hZ hW
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul, hW]
  have hform : ∀ (A : LkM d d) (Z : LkM d 3) (W : LkM 3 3),
      (Z * W)ᴴ * A * (Z * W) = Wᴴ * (Zᴴ * A * Z) * W := by
    intro A Z W
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hXY : (X * U)ᴴ * (Y * V) = lkD c := by
    rw [← hd, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have heig : ∀ (Z : LkM d 3) (W : LkM 3 3), Wᴴ * W = 1 → W * Wᴴ = 1 → ∀ (A : LkM d d),
      A.IsHermitian → ∀ (h1 : ((Z * W)ᴴ * A * (Z * W)).IsHermitian)
      (h2 : (Zᴴ * A * Z).IsHermitian) (i : ℕ), i < 3 →
      (eigs _ h1).getD i 0 = (eigs _ h2).getD i 0 := by
    intro Z W hW1 hW2 A _ h1 h2 i hi
    have h3 := isHermitian_conjTranspose_mul_mul W h2
    rw [lk_eigs_congr (hform A Z W) h1 h3]
    exact lk_eigs_unitary _ W hW1 hW2 h2 h3 i hi
  refine ⟨X * U, Y * V, c, hiso X U hX hU1, hiso Y V hY hV1, hXY, hc, hc0,
    lk_cos_le _ _ c (hiso X U hX hU1) (hiso Y V hY hV1) hXY, heig X U hU1 hU2,
    heig Y V hV1 hV2, ?_⟩
  intro h1 h2 j hj
  have h3 : ((X * U)ᴴ * (Y * V))ᴴ * ((X * U)ᴴ * (Y * V)) =
      Vᴴ * ((Xᴴ * Y)ᴴ * (Xᴴ * Y)) * V := by
    have h4 : (X * U)ᴴ * (Y * V) = Uᴴ * (Xᴴ * Y) * V := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h5 : (Uᴴ * (Xᴴ * Y) * V)ᴴ * (Uᴴ * (Xᴴ * Y) * V) =
        Vᴴ * ((Xᴴ * Y)ᴴ * ((U * Uᴴ) * (Xᴴ * Y))) * V := by
      rw [conjTranspose_mul, conjTranspose_mul Uᴴ, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h4, h5, hU2, Matrix.one_mul]
  have h6 := isHermitian_conjTranspose_mul_mul V h2
  rw [lk_sines_getD _ _ h1 j hj, lk_sines_getD _ _ h2 j hj, lk_eigs_congr h3 h1 h6,
    lk_eigs_unitary _ V hV1 hV2 h2 h6 _ (by omega)]

/-! ## 6. Transport for the pair `H`, `K` (Lemma A in matrix form) -/

/-- A matrix as an operator between Euclidean spaces. -/
noncomputable def lkOp {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) :
    EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (B *ᵥ x.ofLp)
  map_add' x y := by
    rw [WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]
  map_smul' r x := by
    rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]

theorem lkOp_vec {ι κ μ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) (F : Matrix κ μ ℂ)
    (j : μ) : lkOp B (lkVec F j) = lkVec (B * F) j := rfl

theorem lkOp_symm {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (lkOp B).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm _ (star x.ofLp)]
  show star (B *ᵥ x.ofLp) ⬝ᵥ y.ofLp = star x.ofLp ⬝ᵥ (B *ᵥ y.ofLp)
  rw [star_mulVec, hB.eq, dotProduct_mulVec]

theorem lk_mem_span {ι κ : Type*} [Fintype ι] [Fintype κ] (F : Matrix ι κ ℂ)
    (x : EuclideanSpace ℂ ι) : x ∈ Submodule.span ℂ (Set.range (lkVec F)) ↔
      ∃ z : κ → ℂ, ∀ s, x.ofLp s = (F *ᵥ z) s := by
  have h : ∀ (z : κ → ℂ) (s : ι), (∑ i, z i • lkVec F i).ofLp s = (F *ᵥ z) s := by
    intro z s
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show z i * F s i = F s i * z i
    exact mul_comm _ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun s => by rw [← hz, h]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext s
    exact (h z s).trans (hz s).symm

/-- Families in the span of the columns of `F` are `F Z`. -/
theorem lk_fam_span {ι κ μ : Type*} [Fintype ι] [Fintype κ] (F : Matrix ι κ ℂ)
    (u : μ → EuclideanSpace ℂ ι) (h : ∀ j, u j ∈ Submodule.span ℂ (Set.range (lkVec F))) :
    ∃ Z : Matrix κ μ ℂ, lkMat u = F * Z := by
  choose z hz using fun j => (lk_mem_span F (u j)).1 (h j)
  refine ⟨Matrix.of fun k j => z j k, ?_⟩
  ext s j
  rw [Matrix.mul_apply]
  exact hz j s

theorem lk_span_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (F : Matrix ι κ ℂ)
    (Z : Matrix κ μ ℂ) : Submodule.span ℂ (Set.range (lkVec (F * Z))) ≤
      Submodule.span ℂ (Set.range (lkVec F)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine (lk_mem_span F _).2 ⟨fun k => Z k j, fun s => ?_⟩
  show (F * Z) s j = _
  rw [Matrix.mul_apply]
  rfl

theorem lk_map_span {ι κ μ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ)
    (F : Matrix κ μ ℂ) : (Submodule.span ℂ (Set.range (lkVec F))).map (lkOp B) =
      Submodule.span ℂ (Set.range (lkVec (B * F))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem lk_quad_sum {ι : Type*} [Fintype ι] {m : ℕ} (B : Matrix ι ι ℂ)
    (u : Fin m → EuclideanSpace ℂ ι) :
    ∑ j, (inner ℂ (u j) (lkOp B (u j))).re = ((lkMat u)ᴴ * B * lkMat u).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := lk_inner_vec (lkMat u) (B * lkMat u) j j
  rw [← Matrix.mul_assoc] at h
  rw [Matrix.diag_apply, ← h]
  rfl

section Blocks

variable {p q : ℕ}

theorem lk_top_gram (U W : LkM 3 p) :
    (fromRows U (0 : LkM 3 p))ᴴ * fromRows W (0 : LkM 3 p) = Uᴴ * W := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, Matrix.mul_zero,
    add_zero]

theorem lk_low_gram (U W : LkM 3 p) :
    (fromRows (0 : LkM 3 p) U)ᴴ * fromRows (0 : LkM 3 p) W = Uᴴ * W := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, Matrix.mul_zero,
    zero_add]

theorem lk_top_mul (H K : LkM 3 3) (U : LkM 3 p) :
    fromBlocks H 0 0 K * fromRows U (0 : LkM 3 p) = fromRows (H * U) 0 := by
  rw [fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    add_zero]

theorem lk_low_mul (H K : LkM 3 3) (U : LkM 3 p) :
    fromBlocks H 0 0 K * fromRows (0 : LkM 3 p) U = fromRows 0 (K * U) := by
  rw [fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    zero_add]

theorem lk_down_mul (T : LkM 3 3) (U W : LkM 3 p) :
    (fromBlocks (0 : LkM 3 3) 0 T 0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromRows U W : Matrix (Fin 3 ⊕ Fin 3) (Fin p) ℂ) = fromRows 0 (T * U) := by
  simp only [fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero]

theorem lk_rows_mul (U W : LkM 3 p) (Z : LkM p q) :
    fromRows U W * Z = fromRows (U * Z) (W * Z) := fromRows_mul U W Z

theorem lk_rows_low {U W U' W' : LkM 3 p} (h : fromRows U W = fromRows U' W') : W = W' := by
  ext i j
  exact congrFun (congrFun h (Sum.inr i)) j

end Blocks

/-- **Transport.** One side `a` is produced; the other side may be any orthonormal frame `b` of the
image of the span of `a` under `diag t`. -/
theorem lk_transport (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (I : Finset (Fin 3)) (m : ℕ) (hI : I.card = m) :
    ∃ a : LkM 3 m, aᴴ * a = 1 ∧ ∀ b : LkM 3 m, bᴴ * b = 1 →
      (∃ R : LkM m m, lkD t * a = b * R) →
      ∑ i ∈ I, ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) ≤
        (aᴴ * H * a).trace.re - (bᴴ * K * b).trace.re := by
  subst hI
  obtain ⟨U, lam, hlam, hgH, hU1, hU2, hdH⟩ := sp_diag H hH
  obtain ⟨V, mu, hmu, hgK, hV1, hV2, hdK⟩ := sp_diag K hK
  have hUH : Uᴴ * (H * U) = lkD lam := by
    have h : Uᴴ * (U * lkD lam * Uᴴ * U) = (Uᴴ * U) * lkD lam * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    rw [hdH, h, hU1, Matrix.one_mul, Matrix.mul_one]
  have hVK : Vᴴ * (K * V) = lkD mu := by
    have h : Vᴴ * (V * lkD mu * Vᴴ * V) = (Vᴴ * V) * lkD mu * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [hdK, h, hV1, Matrix.one_mul, Matrix.mul_one]
  have hB : (fromBlocks H 0 0 K).IsHermitian := by
    show (fromBlocks H 0 0 K)ᴴ = _
    rw [fromBlocks_conjTranspose, hH.eq, hK.eq, conjTranspose_zero]
  have hF : Orthonormal ℂ (lkVec (fromRows U (0 : LkM 3 3))) :=
    (lk_orth _).2 ((lk_top_gram U U).trans hU1)
  have hG : Orthonormal ℂ (lkVec (fromRows (0 : LkM 3 3) V)) :=
    (lk_orth _).2 ((lk_low_gram V V).trans hV1)
  have hFA : ∀ i j, inner ℂ (lkVec (fromRows U (0 : LkM 3 3)) i)
      (lkOp (fromBlocks H 0 0 K) (lkVec (fromRows U (0 : LkM 3 3)) j)) =
      if i = j then (lam i : ℂ) else 0 := by
    intro i j
    rw [lkOp_vec, lk_inner_vec, lk_top_mul, lk_top_gram, hUH]
    exact diagonal_apply _ i j
  have hGA : ∀ i j, inner ℂ (lkVec (fromRows (0 : LkM 3 3) V) i)
      (lkOp (fromBlocks H 0 0 K) (lkVec (fromRows (0 : LkM 3 3) V) j)) =
      if i = j then (mu i : ℂ) else 0 := by
    intro i j
    rw [lkOp_vec, lk_inner_vec, lk_low_mul, lk_low_gram, hVK]
    exact diagonal_apply _ i j
  have hts : lkD (fun i => (t i)⁻¹) * lkD t = 1 := by
    rw [lkD_mul]
    exact lkD_one _ fun i => inv_mul_cancel₀ (ht i).ne'
  have hJ : (Submodule.span ℂ (Set.range (lkVec (fromRows U (0 : LkM 3 3))))).map
      (lkOp (fromBlocks (0 : LkM 3 3) 0 (lkD t) 0)) =
      Submodule.span ℂ (Set.range (lkVec (fromRows (0 : LkM 3 3) V))) := by
    rw [lk_map_span, lk_down_mul]
    apply le_antisymm
    · have h : fromRows (0 : LkM 3 3) (lkD t * U) =
          fromRows (0 : LkM 3 3) V * (Vᴴ * (lkD t * U)) := by
        rw [lk_rows_mul, Matrix.zero_mul, ← Matrix.mul_assoc V, hV2, Matrix.one_mul]
      rw [h]
      exact lk_span_mul _ _
    · have h : fromRows (0 : LkM 3 3) V = fromRows (0 : LkM 3 3) (lkD t * U) *
          (Uᴴ * (lkD (fun i => (t i)⁻¹) * V)) := by
        have hts' : lkD t * lkD (fun i => (t i)⁻¹) = 1 := by
          rw [lkD_mul]
          exact lkD_one _ fun i => mul_inv_cancel₀ (ht i).ne'
        rw [lk_rows_mul, Matrix.zero_mul, Matrix.mul_assoc (lkD t), ← Matrix.mul_assoc U, hU2,
          Matrix.one_mul, ← Matrix.mul_assoc, hts', Matrix.one_mul]
      rw [h]
      exact lk_span_mul _ _
  obtain ⟨u, w, hu, hw, huF, hspan, hsum⟩ := lemmaA_k3_proved (lkOp (fromBlocks H 0 0 K))
    (lkOp_symm _ hB) _ _ hF hG lam mu hlam hmu hFA hGA
    (lkOp (fromBlocks (0 : LkM 3 3) 0 (lkD t) 0)) hJ I
  obtain ⟨Z, hZ⟩ := lk_fam_span _ u huF
  have hu' : lkMat u = fromRows (U * Z) 0 := by
    rw [hZ, lk_rows_mul, Matrix.zero_mul]
  have hwS : ∀ j, w j ∈ Submodule.span ℂ (Set.range (lkVec
      ((fromBlocks (0 : LkM 3 3) 0 (lkD t) 0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
        (lkMat u : Matrix (Fin 3 ⊕ Fin 3) _ ℂ)))) := by
    intro j
    rw [← lk_map_span, lkVec_mat, hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨R1, hR1⟩ := lk_fam_span _ w hwS
  have hw' : lkMat w = fromRows 0 (lkD t * (U * Z) * R1) := by
    rw [hR1, hu', lk_down_mul, lk_rows_mul, Matrix.zero_mul]
  refine ⟨U * Z, ?_, ?_⟩
  · rw [← lk_top_gram, ← hu']
    exact (lk_orth _).1 hu
  · rintro b hb ⟨R, hR⟩
    have hbQ : lkD t * (U * Z) * R1 = b * (R * R1) := by rw [hR, Matrix.mul_assoc]
    have hQ1 : (R * R1)ᴴ * (R * R1) = 1 := by
      have h1 : (lkMat w)ᴴ * lkMat w = 1 := (lk_orth _).1 hw
      have h2 : (b * (R * R1))ᴴ * (b * (R * R1)) = (R * R1)ᴴ * ((bᴴ * b) * (R * R1)) := by
        rw [conjTranspose_mul b]
        simp only [Matrix.mul_assoc]
      rw [hw', lk_low_gram, hbQ, h2, hb, Matrix.one_mul] at h1
      exact h1
    have hQ2 : (R * R1) * (R * R1)ᴴ = 1 := mul_eq_one_comm.1 hQ1
    have hta : ((lkMat u)ᴴ * fromBlocks H 0 0 K * lkMat u).trace =
        ((U * Z)ᴴ * H * (U * Z)).trace := by
      rw [Matrix.mul_assoc, hu', lk_top_mul, lk_top_gram, ← Matrix.mul_assoc]
    have htb : ((lkMat w)ᴴ * fromBlocks H 0 0 K * lkMat w).trace = (bᴴ * K * b).trace := by
      rw [Matrix.mul_assoc, hw', lk_low_mul, lk_low_gram, hbQ]
      have h3 : (b * (R * R1))ᴴ * (K * (b * (R * R1))) =
          (R * R1)ᴴ * (bᴴ * K * b * (R * R1)) := by
        rw [conjTranspose_mul b]
        simp only [Matrix.mul_assoc]
      rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc _ (R * R1), hQ2, Matrix.mul_one]
    have hs : ∑ i ∈ I, ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) =
        ∑ i ∈ I, (lam i - mu i) :=
      Finset.sum_congr rfl fun i _ => by rw [hgH i, hgK i]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, lk_quad_sum, lk_quad_sum, hta, htb] at hsum
    rw [hs, Finset.sum_sub_distrib]
    exact hsum

/-- Transport for one index, with vectors. -/
theorem lk_transport_one (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (i : Fin 3) :
    ∃ a : Fin 3 → ℂ, lkN a = 1 ∧ ∀ (b : Fin 3 → ℂ) (r : ℝ), lkN b = 1 →
      lkD t *ᵥ a = (r : ℂ) • b →
      (eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0 ≤
        lkR a (H *ᵥ a) - lkR b (K *ᵥ b) := by
  obtain ⟨a, ha, h⟩ := lk_transport H K hH hK t ht {i} 1 (Finset.card_singleton i)
  have htr : ∀ (B : LkM 3 3) (x : LkM 3 1),
      (xᴴ * B * x).trace.re = lkR (fun s => x s 0) (B *ᵥ fun s => x s 0) := by
    intro B x
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  refine ⟨fun s => a s 0, ?_, ?_⟩
  · rw [lk_col, ha, Matrix.one_apply_eq, Complex.one_re]
  · intro b r hb hab
    have hb1 : (Matrix.of fun (s : Fin 3) (_ : Fin 1) => b s)ᴴ *
        (Matrix.of fun (s : Fin 3) (_ : Fin 1) => b s) = 1 := by
      ext x y
      have hx : x = 0 := Subsingleton.elim _ _
      have hy : y = 0 := Subsingleton.elim _ _
      subst hx
      subst hy
      rw [Matrix.one_apply_eq, Matrix.mul_apply]
      have h1 : ∀ s, star (b s) * b s = ((‖b s‖ ^ 2 : ℝ) : ℂ) := fun s => sp_star_mul (b s)
      have h2 : (∑ s, ‖b s‖ ^ 2 : ℝ) = 1 := by
        rw [← sp_norm_dot]
        exact hb
      have h3 : ∑ s, star (b s) * b s = (1 : ℂ) := by
        rw [Finset.sum_congr rfl fun s _ => h1 s, ← Complex.ofReal_sum, h2, Complex.ofReal_one]
      exact h3
    have h4 := h _ hb1 ⟨Matrix.of fun _ _ => (r : ℂ), by
      ext s x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      have h5 := congrFun hab s
      rw [mulVec_diagonal] at h5
      rw [diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one]
      exact h5.trans (mul_comm _ _)⟩
    rw [Finset.sum_singleton, htr, htr] at h4
    exact h4


/-! ## 7. Counting for differences of two Gram matrices -/

/-- **Counting.** If `w = P (up s) + Q (um s)` satisfies `|w|² ≤ sig (|up s|² - |um s|²)` on a space
of dimension at least `m - e`, then eigenvalue number `e` of `P P* - Q Q*` is at most `sig`. -/
theorem lk_count {d m : ℕ} {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    (P Q : LkM d m) (hD : (P * Pᴴ - Q * Qᴴ).IsHermitian) (sig : ℝ) (hsig : 0 ≤ sig)
    (up um : S →ₗ[ℂ] (Fin m → ℂ)) (hinj : ∀ s, up s = 0 → um s = 0 → s = 0)
    (hw : ∀ s, lkN (P *ᵥ up s + Q *ᵥ um s) ≤ sig * (lkN (up s) - lkN (um s)))
    (hle : ∀ s, lkN (um s) ≤ lkN (up s)) (e : ℕ) (he : e < d)
    (hS : m ≤ e + Module.finrank ℂ S) : (eigs _ hD).getD e 0 ≤ sig := by
  refine sp_getD_le_of_count _ hD sig e he fun Z hZ => ?_
  by_contra hlt
  have hcard : Fintype.card (Fin m) < Module.finrank ℂ (Z × S) := by
    rw [Module.finrank_prod, Fintype.card_fin]
    omega
  obtain ⟨⟨z, s⟩, hx0, hx⟩ := sp_exists_ne_zero (E := Z × S) (fun j : Fin m =>
    (lkCo Pᴴ j ∘ₗ Z.subtype ∘ₗ LinearMap.fst ℂ Z S) -
      (LinearMap.proj j ∘ₗ up ∘ₗ LinearMap.snd ℂ Z S)) hcard
  have hzs : Pᴴ *ᵥ (z : Fin d → ℂ) = up s := funext fun j => sub_eq_zero.1 (hx j)
  by_cases hz : (z : Fin d → ℂ) = 0
  · have h1 : up s = 0 := by rw [← hzs, hz, mulVec_zero]
    have h2 : um s = 0 := by
      apply lkN_eq_zero
      have h3 := hle s
      rw [h1, lkN_zero] at h3
      exact h3
    refine hx0 (Prod.ext (Subtype.ext hz) (hinj s h1 h2))
  · have hform := hZ z z.2 hz
    have hf1 : (star (z : Fin d → ℂ) ⬝ᵥ ((P * Pᴴ - Q * Qᴴ) *ᵥ (z : Fin d → ℂ))).re =
        lkN (up s) - lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) := by
      show lkR (z : Fin d → ℂ) ((P * Pᴴ - Q * Qᴴ) *ᵥ (z : Fin d → ℂ)) = _
      rw [sub_mulVec, lkR_sub, lk_gram, lk_gram, hzs]
    rw [hf1] at hform
    have hform' : sig * lkN (z : Fin d → ℂ) < lkN (up s) - lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) := hform
    have h2 := lkN_nonneg ((P *ᵥ up s + Q *ᵥ um s) - (sig : ℂ) • (z : Fin d → ℂ))
    have h3 : lkR (P *ᵥ up s + Q *ᵥ um s) (z : Fin d → ℂ) =
        lkN (up s) + lkR (Qᴴ *ᵥ (z : Fin d → ℂ)) (um s) := by
      rw [lkR_comm, lkR_add, lkR_mulVec, lkR_mulVec, hzs]
      rfl
    rw [lkN_sub, lkR_smul, lkN_smul, h3] at h2
    have h4 := lkN_nonneg (Qᴴ *ᵥ (z : Fin d → ℂ) + um s)
    rw [lkN_add] at h4
    have h1 := hw s
    have h5 := hle s
    generalize lkN (P *ᵥ up s + Q *ᵥ um s) = W at h1 h2
    generalize lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) = y at hform' h4
    generalize lkR (Qᴴ *ᵥ (z : Fin d → ℂ)) (um s) = r at h2 h4
    generalize lkN (z : Fin d → ℂ) = N at hform' h2
    have hk : ∀ w, lkN w = 0 → ∀ v : Fin d → ℂ, lkR w v = 0 := by
      intro w hw0 v
      rw [lkN_eq_zero w hw0.le, lkR_comm, ← sub_self (0 : Fin d → ℂ), lkR_sub, sub_self]
    rcases hsig.eq_or_lt with h0 | hpos
    · have h6 : lkN (P *ᵥ up s + Q *ᵥ um s) = 0 := by
        refine le_antisymm ?_ (lkN_nonneg _)
        have h7 := hw s
        rw [← h0, zero_mul] at h7
        exact h7
      rw [hk _ h6 z] at h3
      rw [← h0, zero_mul] at hform'
      have h8 := lkN_nonneg (Qᴴ *ᵥ (z : Fin d → ℂ) + um s)
      rw [lkN_add] at h8
      have h9 : 0 < lkN (up s) - lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) := by
        rw [← h0, zero_mul] at hform
        exact hform
      linarith
    · have h6 := mul_lt_mul_of_pos_left hform' hpos
      have h7 := mul_nonneg hpos.le h4
      nlinarith

/-- `|P p + Q q|²` when `P* Q` is diagonal. -/
theorem lk_two_norm {d m : ℕ} (P Q : LkM d m) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (C : Fin m → ℝ) (h : Pᴴ * Q = lkD C) (p q : Fin m → ℂ) :
    lkN (P *ᵥ p + Q *ᵥ q) = ∑ i, ((p i).re ^ 2 + (p i).im ^ 2 +
      2 * C i * ((p i).re * (q i).re + (p i).im * (q i).im) + ((q i).re ^ 2 + (q i).im ^ 2)) := by
  have h1 : lkR (P *ᵥ p) (Q *ᵥ q) =
      ∑ i, C i * ((p i).re * (q i).re + (p i).im * (q i).im) := by
    rw [lkR_comm, lkR_mulVec, mulVec_mulVec, h, lkR_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  rw [lkN_add, lk_iso P hP, lk_iso Q hQ, h1, lkN_sum, lkN_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The weight `kap = c / (1 + sig)` for `c² + sig² = 1`. -/
theorem lk_kappa (c sig : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ sig) (h : c ^ 2 + sig ^ 2 = 1) :
    ∃ k : ℝ, 0 ≤ k ∧ k * c = 1 - sig ∧ k ^ 2 * (1 + sig) = 1 - sig ∧ c * (1 + k ^ 2) = 2 * k := by
  have h1 : (0 : ℝ) < 1 + sig := by linarith
  have h2 : (c / (1 + sig)) * (1 + sig) = c := div_mul_cancel₀ c h1.ne'
  generalize hk : c / (1 + sig) = k at h2
  have hk0 : 0 ≤ k := by
    rw [← hk]
    exact div_nonneg hc h1.le
  have h3 : k * c = 1 - sig := by
    apply mul_right_cancel₀ h1.ne'
    linear_combination c * h2 + h
  have h4 : k ^ 2 * (1 + sig) = 1 - sig := by linear_combination k * h2 + h3
  refine ⟨k, hk0, h3, h4, ?_⟩
  linear_combination (-(1 + k ^ 2)) * h2 + k * h4

theorem lk_sqrt_sq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith)]
  ring

theorem lk_gram_diff_herm {d m : ℕ} (P Q : LkM d m) : (P * Pᴴ - Q * Qᴴ).IsHermitian :=
  (isHermitian_mul_conjTranspose_self P).sub (isHermitian_mul_conjTranspose_self Q)

/-- Two frames with `P* Q = diag C`: eigenvalue number `e` of the difference of projections. -/
theorem lk_same {d m : ℕ} (P Q : LkM d m) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (C : Fin m → ℝ) (h : Pᴴ * Q = lkD C) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (e : ℕ) (he : e < m)
    (hC : ∀ i : Fin m, e ≤ (i : ℕ) → c ≤ C i) :
    (eigs _ (lk_gram_diff_herm P Q)).getD e 0 ≤ Real.sqrt (1 - c ^ 2) := by
  have hs := Real.sqrt_nonneg (1 - c ^ 2)
  have hcs := lk_sqrt_sq c hc hc1
  generalize Real.sqrt (1 - c ^ 2) = sig at hs hcs ⊢
  obtain ⟨k, hk0, hk1, hk2, hk3⟩ := lk_kappa c sig hc hs hcs
  have hkle : k ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg k) hs]
  have hdim := lk_ker_dim (fun j : Fin e =>
    (LinearMap.proj (⟨j, j.2.trans he⟩ : Fin m) : (Fin m → ℂ) →ₗ[ℂ] ℂ))
  rw [Module.finrank_fin_fun, Fintype.card_fin] at hdim
  generalize hKdef : LinearMap.ker (LinearMap.pi fun j : Fin e =>
    (LinearMap.proj (⟨j, j.2.trans he⟩ : Fin m) : (Fin m → ℂ) →ₗ[ℂ] ℂ)) = K at hdim
  have hK : ∀ s ∈ K, ∀ i : Fin m, (i : ℕ) < e → s i = 0 := by
    intro s hsK i hi
    rw [← hKdef] at hsK
    exact congrFun (LinearMap.mem_ker.1 hsK) (⟨i, hi⟩ : Fin e)
  have hum : ∀ s : K, lkN ((((-k : ℝ) : ℂ) • K.subtype) s) = k ^ 2 * lkN (s : Fin m → ℂ) := by
    intro s
    show lkN (((-k : ℝ) : ℂ) • (s : Fin m → ℂ)) = _
    rw [lkN_smul, neg_sq]
  refine lk_count P Q _ sig hs K.subtype (((-k : ℝ) : ℂ) • K.subtype)
    (fun s h1 _ => Subtype.ext h1) (fun s => ?_) (fun s => ?_) e
    (he.trans_le (sp_isometry_le P hP)) hdim
  · rw [hum]
    show lkN (P *ᵥ (s : Fin m → ℂ) + Q *ᵥ (((-k : ℝ) : ℂ) • (s : Fin m → ℂ))) ≤
      sig * (lkN (s : Fin m → ℂ) - k ^ 2 * lkN (s : Fin m → ℂ))
    rw [lk_two_norm P Q hP hQ C h, show sig * (lkN (s : Fin m → ℂ) - k ^ 2 *
      lkN (s : Fin m → ℂ)) = (sig * (1 - k ^ 2)) * lkN (s : Fin m → ℂ) by ring, lkN_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases lt_or_ge (i : ℕ) e with hi | hi
    · rw [hK s s.2 i hi, Complex.zero_re, Complex.zero_im]
      norm_num
    · have h1 := hC i hi
      have h2 : 0 ≤ ((s : Fin m → ℂ) i).re ^ 2 + ((s : Fin m → ℂ) i).im ^ 2 := by positivity
      generalize ((s : Fin m → ℂ) i).re = x at h2
      generalize ((s : Fin m → ℂ) i).im = y at h2
      have h3 : 0 ≤ (x ^ 2 + y ^ 2) * (k * (C i - c)) :=
        mul_nonneg h2 (mul_nonneg hk0 (sub_nonneg.2 h1))
      have h4 : sig * (1 - k ^ 2) * (x ^ 2 + y ^ 2) -
          (x ^ 2 + y ^ 2 + 2 * C i * (x * (-k * x) + y * (-k * y)) +
            ((-k * x) ^ 2 + (-k * y) ^ 2)) = 2 * ((x ^ 2 + y ^ 2) * (k * (C i - c))) := by
        linear_combination (x ^ 2 + y ^ 2) * (2 * hk1 - hk2)
      linarith
  · rw [hum]
    show k ^ 2 * lkN (s : Fin m → ℂ) ≤ lkN (s : Fin m → ℂ)
    nlinarith [lkN_nonneg (s : Fin m → ℂ)]

/-- The scalar identity behind the mixed case. -/
theorem lk_scal (u1 u2 v1 v2 T C c sig k : ℝ) (k1 : k * c = 1 - sig)
    (k2 : k ^ 2 * (1 + sig) = 1 - sig) (k3 : c * (1 + k ^ 2) = 2 * k)
    (h : 2 * C * T = c * (1 + T ^ 2) ∨ (u1 = k * v1 ∧ u2 = k * v2)) :
    (u1 - k * v1) ^ 2 + (u2 - k * v2) ^ 2 +
      2 * C * ((u1 - k * v1) * (T * (v1 - k * u1)) + (u2 - k * v2) * (T * (v2 - k * u2))) +
      ((T * (v1 - k * u1)) ^ 2 + (T * (v2 - k * u2)) ^ 2) =
    sig * ((u1 ^ 2 + u2 ^ 2) * (1 - k ^ 2 * T ^ 2) + (v1 ^ 2 + v2 ^ 2) * (T ^ 2 - k ^ 2)) := by
  rcases h with h | ⟨h1, h2⟩
  · linear_combination ((u1 - k * v1) * (v1 - k * u1) + (u2 - k * v2) * (v2 - k * u2)) * h +
      (1 + T ^ 2) * (u1 * v1 + u2 * v2) * k3 -
      (1 + T ^ 2) * (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2) * k1 +
      ((u1 ^ 2 + u2 ^ 2) * T ^ 2 + (v1 ^ 2 + v2 ^ 2)) * k2
  · subst h1
    subst h2
    linear_combination (-(T ^ 2 * (v1 ^ 2 + v2 ^ 2) * (1 - k ^ 2))) * k2

/-- The degenerate level `sig = 0` of the same estimate. -/
theorem lk_scal_zero (u1 u2 v1 v2 T C c k : ℝ) (hC : C ≤ 1) (hT : 0 ≤ T) (hc : 0 ≤ c)
    (k1 : k * c = 1) (k2 : k ^ 2 = 1) (h : 2 * C * T = c * (1 + T ^ 2) ∨ (u1 = k * v1 ∧ u2 = k * v2)) :
    0 ≤ (u1 ^ 2 + u2 ^ 2) * (1 - k ^ 2 * T ^ 2) + (v1 ^ 2 + v2 ^ 2) * (T ^ 2 - k ^ 2) := by
  have hc2 : c ^ 2 = 1 := by
    have h1 : (k * c) ^ 2 = 1 := by rw [k1, one_pow]
    rw [mul_pow, k2, one_mul] at h1
    exact h1
  have hc1 : c = 1 := by
    have h1 : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith
  rcases h with h | ⟨h1, h2⟩
  · have hT1 : (T - 1) ^ 2 ≤ 0 := by
      rw [hc1] at h
      nlinarith [mul_nonneg hT (sub_nonneg.2 hC)]
    have hT2 : T - 1 = 0 := by
      have h3 : (T - 1) ^ 2 = 0 := le_antisymm hT1 (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).1 h3
    have hT3 : T = 1 := by linarith
    rw [hT3, k2]
    norm_num
  · refine le_of_eq ?_
    rw [h1, h2]
    linear_combination (T ^ 2 * (v1 ^ 2 + v2 ^ 2) * (1 + k ^ 2)) * k2

/-- A matrix with two given columns. -/
def lkTwo {d : ℕ} (u w : Fin d → ℂ) : LkM d 2 := Matrix.of fun i => ![u i, w i]

theorem lkTwo_mulVec {d : ℕ} (u w : Fin d → ℂ) (v : Fin 2 → ℂ) :
    lkTwo u w *ᵥ v = v 0 • u + v 1 • w := by
  funext i
  show ∑ j, lkTwo u w i j * v j = v 0 * u i + v 1 * w i
  rw [Fin.sum_univ_two]
  show u i * v 0 + w i * v 1 = _
  ring

theorem lkTwo_gram {d : ℕ} (u w : Fin d → ℂ) :
    lkTwo u w * (lkTwo u w)ᴴ = lkTwo w u * (lkTwo w u)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_comm _ _

theorem lkTwo_trace {d : ℕ} (A : LkM d d) (u w : Fin d → ℂ) :
    ((lkTwo u w)ᴴ * A * lkTwo u w).trace.re = lkR u (A *ᵥ u) + lkR w (A *ᵥ w) := by
  rw [Matrix.trace, Fin.sum_univ_two, Complex.add_re, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- **Mixed case, one level.** `P = [X a, Y b']`, `Q = [Y a', X b]`, where `a'`, `b'` are the
normalised images of `a`, `b` under `diag T`. -/
theorem lk_mixed {d : ℕ} (X Y : LkM d 2) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (C : Fin 2 → ℝ)
    (hXY : Xᴴ * Y = lkD C) (hC1 : ∀ i, C i ≤ 1) (T : Fin 2 → ℝ) (hT : ∀ i, 0 ≤ T i)
    (a b a' b' : Fin 2 → ℂ) (ha : lkN a = 1) (hb : lkN b = 1) (ha' : lkN a' = 1)
    (hb' : lkN b' = 1) (ma mb : ℝ) (hmb0 : mb ≠ 0) (hma : (ma : ℂ) • a' = lkD T *ᵥ a)
    (hmb : (mb : ℂ) • b' = lkD T *ᵥ b) (c sig k : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ sig)
    (k1 : k * c = 1 - sig) (k2 : k ^ 2 * (1 + sig) = 1 - sig) (k3 : c * (1 + k ^ 2) = 2 * k)
    (S : Submodule ℂ (Fin 2 → ℂ)) (e : ℕ) (he : e < d) (hS : 2 ≤ e + Module.finrank ℂ S)
    (hcond : ∀ s ∈ S, ∀ i, 2 * C i * T i = c * (1 + T i ^ 2) ∨
      s 0 * a i = (k : ℂ) * (s 1 * b i)) :
    (eigs _ (lk_gram_diff_herm (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)))).getD e 0 ≤
      sig := by
  have hma2 : ma ^ 2 = ∑ i, T i ^ 2 * ((a i).re ^ 2 + (a i).im ^ 2) := by
    have h1 := congrArg lkN hma
    rw [lkN_smul, ha', mul_one, lkN_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hmb2 : mb ^ 2 = ∑ i, T i ^ 2 * ((b i).re ^ 2 + (b i).im ^ 2) := by
    have h1 := congrArg lkN hmb
    rw [lkN_smul, hb', mul_one, lkN_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  obtain ⟨up, hup⟩ : ∃ up : S →ₗ[ℂ] (Fin 2 → ℂ), ∀ s : S, up s 0 = (s : Fin 2 → ℂ) 0 ∧
      up s 1 = (mb : ℂ) * (s : Fin 2 → ℂ) 1 := by
    refine ⟨(lkD ![1, mb]).mulVecLin ∘ₗ S.subtype, fun s => ⟨?_, ?_⟩⟩
    · show (lkD ![1, mb] *ᵥ (s : Fin 2 → ℂ)) 0 = _
      rw [mulVec_diagonal]
      show ((1 : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_one, one_mul]
    · show (lkD ![1, mb] *ᵥ (s : Fin 2 → ℂ)) 1 = _
      rw [mulVec_diagonal]
      rfl
  obtain ⟨um, hum⟩ : ∃ um : S →ₗ[ℂ] (Fin 2 → ℂ), ∀ s : S,
      um s 0 = ((-(k * ma) : ℝ) : ℂ) * (s : Fin 2 → ℂ) 0 ∧
      um s 1 = ((-k : ℝ) : ℂ) * (s : Fin 2 → ℂ) 1 := by
    refine ⟨(lkD ![-(k * ma), -k]).mulVecLin ∘ₗ S.subtype, fun s => ⟨?_, ?_⟩⟩
    · show (lkD ![-(k * ma), -k] *ᵥ (s : Fin 2 → ℂ)) 0 = _
      rw [mulVec_diagonal]
      rfl
    · show (lkD ![-(k * ma), -k] *ᵥ (s : Fin 2 → ℂ)) 1 = _
      rw [mulVec_diagonal]
      rfl
  -- `w` in the coordinates of the two frames
  have hw : ∀ s : S, lkTwo (X *ᵥ a) (Y *ᵥ b') *ᵥ up s + lkTwo (Y *ᵥ a') (X *ᵥ b) *ᵥ um s =
      X *ᵥ (fun i => (s : Fin 2 → ℂ) 0 * a i - (k : ℂ) * ((s : Fin 2 → ℂ) 1 * b i)) +
      Y *ᵥ (fun i => (T i : ℂ) * ((s : Fin 2 → ℂ) 1 * b i - (k : ℂ) *
        ((s : Fin 2 → ℂ) 0 * a i))) := by
    intro s
    have hp : (fun i => (s : Fin 2 → ℂ) 0 * a i - (k : ℂ) * ((s : Fin 2 → ℂ) 1 * b i)) =
        ((s : Fin 2 → ℂ) 0) • a + (((-k : ℝ) : ℂ) * (s : Fin 2 → ℂ) 1) • b := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_neg]
      ring
    have hq : (fun i => (T i : ℂ) * ((s : Fin 2 → ℂ) 1 * b i - (k : ℂ) *
        ((s : Fin 2 → ℂ) 0 * a i))) = ((mb : ℂ) * (s : Fin 2 → ℂ) 1) • b' +
        (((-(k * ma) : ℝ) : ℂ) * (s : Fin 2 → ℂ) 0) • a' := by
      funext i
      have h1 : (ma : ℂ) * a' i = (T i : ℂ) * a i := by
        have h := congrFun hma i
        rw [mulVec_diagonal] at h
        exact h
      have h2 : (mb : ℂ) * b' i = (T i : ℂ) * b i := by
        have h := congrFun hmb i
        rw [mulVec_diagonal] at h
        exact h
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_mul]
      linear_combination (k : ℂ) * (s : Fin 2 → ℂ) 0 * h1 - (s : Fin 2 → ℂ) 1 * h2
    rw [hp, hq, lkTwo_mulVec, lkTwo_mulVec, (hup s).1, (hup s).2, (hum s).1, (hum s).2,
      mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul]
    abel
  have hdiff : ∀ s : S, lkN (up s) - lkN (um s) =
      ∑ i, ((((s : Fin 2 → ℂ) 0 * a i).re ^ 2 + ((s : Fin 2 → ℂ) 0 * a i).im ^ 2) *
        (1 - k ^ 2 * T i ^ 2) + (((s : Fin 2 → ℂ) 1 * b i).re ^ 2 +
        ((s : Fin 2 → ℂ) 1 * b i).im ^ 2) * (T i ^ 2 - k ^ 2)) := by
    intro s
    rw [lkN_sum, Fin.sum_univ_two] at ha hb
    rw [Fin.sum_univ_two] at hma2 hmb2
    rw [lkN_sum, lkN_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, (hup s).1,
      (hup s).2, (hum s).1, (hum s).2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    generalize ((s : Fin 2 → ℂ) 0).re = x0
    generalize ((s : Fin 2 → ℂ) 0).im = y0
    generalize ((s : Fin 2 → ℂ) 1).re = x1
    generalize ((s : Fin 2 → ℂ) 1).im = y1
    linear_combination (-(x0 ^ 2 + y0 ^ 2)) * ha + k ^ 2 * (x1 ^ 2 + y1 ^ 2) * hb -
      k ^ 2 * (x0 ^ 2 + y0 ^ 2) * hma2 + (x1 ^ 2 + y1 ^ 2) * hmb2
  have hcond' : ∀ s : S, ∀ i, 2 * C i * T i = c * (1 + T i ^ 2) ∨
      (((s : Fin 2 → ℂ) 0 * a i).re = k * ((s : Fin 2 → ℂ) 1 * b i).re ∧
        ((s : Fin 2 → ℂ) 0 * a i).im = k * ((s : Fin 2 → ℂ) 1 * b i).im) := by
    intro s i
    refine (hcond s s.2 i).imp id fun h => ?_
    rw [h, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨rfl, rfl⟩
  have hest : ∀ s : S, lkN (lkTwo (X *ᵥ a) (Y *ᵥ b') *ᵥ up s +
      lkTwo (Y *ᵥ a') (X *ᵥ b) *ᵥ um s) = sig * (lkN (up s) - lkN (um s)) := by
    intro s
    rw [hw s, lk_two_norm X Y hX hY C hXY, hdiff s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact lk_scal _ _ _ _ (T i) (C i) c sig k k1 k2 k3 (hcond' s i)
  refine lk_count _ _ _ sig hs up um ?_ (fun s => (hest s).le) (fun s => ?_) e he hS
  · intro s h1 _
    have h2 : (s : Fin 2 → ℂ) 0 = 0 := by
      rw [← (hup s).1, h1]
      rfl
    have h3 : (mb : ℂ) * (s : Fin 2 → ℂ) 1 = 0 := by
      rw [← (hup s).2, h1]
      rfl
    have h4 : (s : Fin 2 → ℂ) 1 = 0 :=
      (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 hmb0)
    refine Subtype.ext (funext ?_)
    exact Fin.forall_fin_two.2 ⟨h2, h4⟩
  · rcases hs.eq_or_lt with h0 | hpos
    · have h1 : 0 ≤ lkN (up s) - lkN (um s) := by
        rw [hdiff s]
        rw [← h0, sub_zero] at k1
        rw [← h0, sub_zero, add_zero, mul_one] at k2
        exact Finset.sum_nonneg fun i _ =>
          lk_scal_zero _ _ _ _ (T i) (C i) c k (hC1 i) (hT i) hc k1 k2 (hcond' s i)
      linarith
    · have h1 := hest s
      have h2 : 0 ≤ sig * (lkN (up s) - lkN (um s)) := by
        rw [← h1]
        exact lkN_nonneg _
      have h3 := (mul_nonneg_iff_of_pos_left hpos).1 h2
      linarith

/-! ## 8. Lemma T for differences of Gram matrices -/

theorem lk_rank_le {d m : ℕ} (P Q : LkM d m) (hD : (P * Pᴴ - Q * Qᴴ).IsHermitian) (j : ℕ)
    (hmj : m ≤ j) (hj : j < d) : (eigs _ hD).getD j 0 ≤ 0 := by
  refine lk_top_le _ hD (fun a : Fin m => lkCo Pᴴ a) 0 j hj (by rw [Fintype.card_fin]; exact hmj) ?_
  intro v hv
  have h0 : Pᴴ *ᵥ v = 0 := funext fun a => hv a
  rw [sub_mulVec, lkR_sub, lk_gram, lk_gram, h0, lkN_zero, zero_mul]
  linarith [lkN_nonneg (Qᴴ *ᵥ v)]

theorem lk_traceT {d m : ℕ} (A : LkM d d) (hA : A.IsHermitian) (P Q : LkM d m) (h2 : 2 * m ≤ d)
    (htr : (Pᴴ * P).trace = (Qᴴ * Q).trace) (tau : ℕ → ℝ) (htau : Antitone tau)
    (htau0 : ∀ j, 0 ≤ tau j)
    (h1 : ∀ e, e < m → (eigs _ (lk_gram_diff_herm P Q)).getD e 0 ≤ tau e)
    (h1' : ∀ e, e < m → (eigs _ (lk_gram_diff_herm Q P)).getD e 0 ≤ tau e) :
    (Pᴴ * A * P).trace.re - (Qᴴ * A * Q).trace.re ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * tau j := by
  have hD := lk_gram_diff_herm P Q
  have hcyc : ∀ R : LkM d m, (A * (R * Rᴴ)).trace = (Rᴴ * A * R).trace := by
    intro R
    rw [Matrix.trace_mul_comm A, Matrix.trace_mul_cycle Rᴴ A R]
  have hneg : ∀ j, j < d → (eigs _ (lk_gram_diff_herm Q P)).getD j 0 =
      -(eigs _ hD).getD (d - 1 - j) 0 := by
    intro j hj
    rw [← lk_eigs_neg _ hD hD.neg j hj]
    exact congrArg (fun L => L.getD j 0) (lk_eigs_congr (neg_sub _ _).symm _ _)
  have h := lemmaT_proved A (P * Pᴴ - Q * Qᴴ) hA hD m h2 tau htau htau0
    (by rw [Matrix.trace_sub, Matrix.trace_mul_comm P, Matrix.trace_mul_comm Q, htr, sub_self])
    (fun j hj => h1 j hj)
    (fun j hj => by
      have h3 := h1' j hj
      rw [hneg j (by omega)] at h3
      linarith)
    (fun j hj hjd => lk_rank_le P Q hD j hj hjd)
    (fun j hj hjd => by
      have h3 := lk_rank_le Q P (lk_gram_diff_herm Q P) j hj hjd
      rw [hneg j hjd] at h3
      linarith)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcyc, hcyc] at h
  exact h


/-! ## 9. The frame produced by `diag t` -/

/-- Singular values of `diag t` on an isometry. -/
theorem lk_frame (t : Fin 3 → ℝ) (ht : Monotone t) (ht1 : ∀ i, 1 ≤ t i) {m : ℕ} (P : LkM 3 m)
    (hP : Pᴴ * P = 1) : ∃ (V : LkM m m) (r : Fin m → ℝ) (B : LkM 3 m),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Bᴴ * B = 1 ∧ lkD t * (P * V) = B * lkD r ∧ (∀ j, 1 ≤ r j) ∧
      ∀ (j : Fin m) (h : (j : ℕ) < 3), t ⟨j, h⟩ ≤ r j := by
  have hm3 := sp_isometry_le P hP
  have hT : (lkD fun i => t i ^ 2).IsHermitian := lkD_herm _
  have hG : (Pᴴ * (lkD fun i => t i ^ 2) * P).IsHermitian := isHermitian_conjTranspose_mul_mul P hT
  obtain ⟨V, lam, -, hg, hV1, hV2, hd⟩ := sp_diag _ hG.neg
  have ht0 : ∀ i, 0 ≤ t i := fun i => zero_le_one.trans (ht1 i)
  have hlow : ∀ (j : Fin m) (h : (j : ℕ) < 3), t ⟨j, h⟩ ^ 2 ≤ -lam j := by
    intro j h
    have h1 := (sp_interlacing _ hT P hP hG).2 ((j : ℕ) + 1) (by omega) j.2
    have h2 := lk_eigs_diag_mono (fun i => t i ^ 2)
      (fun a b hab => pow_le_pow_left₀ (ht0 a) (ht hab) 2) hT (Fin.rev ⟨j, h⟩)
    rw [Fin.rev_rev, Fin.val_rev] at h2
    have h3 := lk_eigs_neg _ hG hG.neg (j : ℕ) j.2
    rw [hg j, show m - 1 - (j : ℕ) = m - ((j : ℕ) + 1) by omega] at h3
    have h4 : (eigs (lkD fun i => t i ^ 2) hT).getD (3 - ((j : ℕ) + 1)) 0 = t ⟨j, h⟩ ^ 2 := h2
    rw [h4] at h1
    linarith
  have hone : ∀ j, 1 ≤ -lam j := by
    intro j
    have h1 := hlow j (j.2.trans_le hm3)
    have h2 := ht1 ⟨j, j.2.trans_le hm3⟩
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r : Fin m → ℝ, ∀ j, r j = Real.sqrt (-lam j) := ⟨_, fun j => rfl⟩
  have hr2 : ∀ j, r j ^ 2 = -lam j := fun j => by
    rw [hr j, Real.sq_sqrt (zero_le_one.trans (hone j))]
  have hr1 : ∀ j, 1 ≤ r j := fun j => by
    rw [hr j]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact hone j)
  have hgram : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) = lkD fun j => r j ^ 2 := by
    have h1 : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) =
        -(Vᴴ * (-(Pᴴ * (lkD t * lkD t) * P)) * V) := by
      rw [conjTranspose_mul (lkD t), conjTranspose_mul P, lkD_star, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg]
      simp only [Matrix.mul_assoc]
    have h2 : lkD t * lkD t = lkD fun i => t i ^ 2 := by
      rw [lkD_mul]
      exact congrArg lkD (funext fun i => (sq (t i)).symm)
    have h3 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hd, h3, hV1, Matrix.one_mul, Matrix.mul_one, ← lkD_neg]
    exact congrArg lkD (funext fun j => (hr2 j).symm)
  have hrne : ∀ j, r j ≠ 0 := fun j => (zero_lt_one.trans_le (hr1 j)).ne'
  refine ⟨V, r, lkD t * (P * V) * lkD fun j => (r j)⁻¹, hV1, hV2, ?_, ?_, hr1, ?_⟩
  · have h1 : (lkD t * (P * V) * lkD fun j => (r j)⁻¹)ᴴ *
        (lkD t * (P * V) * lkD fun j => (r j)⁻¹) =
        (lkD fun j => (r j)⁻¹) * ((lkD t * (P * V))ᴴ * (lkD t * (P * V))) *
          lkD fun j => (r j)⁻¹ := by
      rw [conjTranspose_mul (lkD t * (P * V)), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hgram, lkD_mul, lkD_mul]
    refine lkD_one _ fun j => ?_
    have h2 := hrne j
    field_simp
  · rw [Matrix.mul_assoc _ (lkD fun j => (r j)⁻¹), lkD_mul,
      lkD_one _ fun j => inv_mul_cancel₀ (hrne j), Matrix.mul_one]
  · intro j h
    rw [hr j]
    exact Real.le_sqrt_of_sq_le (hlow j h)

/-- The multipliers `t_i = (c_i + √(c_i² - c_0²)) / c_0`. -/
theorem lk_mult (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0) :
    ∃ t : Fin 3 → ℝ, Monotone t ∧ (∀ i, 1 ≤ t i) ∧
      ∀ i, 2 * c i * t i = c 0 * (1 + t i ^ 2) := by
  have hle : ∀ i, c 0 ≤ c i := fun i => hc (Fin.zero_le i)
  have hnn : ∀ i, 0 ≤ c i ^ 2 - c 0 ^ 2 := fun i =>
    sub_nonneg.2 (pow_le_pow_left₀ h0.le (hle i) 2)
  refine ⟨fun i => (c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0, ?_, fun i => ?_, fun i => ?_⟩
  · intro i j hij
    have h1 : Real.sqrt (c i ^ 2 - c 0 ^ 2) ≤ Real.sqrt (c j ^ 2 - c 0 ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ (h0.le.trans (hle i)) (hc hij) 2) _)
    exact div_le_div_of_nonneg_right (add_le_add (hc hij) h1) h0.le
  · show 1 ≤ (c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0
    rw [le_div_iff₀ h0, one_mul]
    linarith [hle i, Real.sqrt_nonneg (c i ^ 2 - c 0 ^ 2)]
  · show 2 * c i * ((c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0) =
      c 0 * (1 + ((c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0) ^ 2)
    have h1 := Real.sq_sqrt (hnn i)
    generalize Real.sqrt (c i ^ 2 - c 0 ^ 2) = q at h1 ⊢
    have h2 : c 0 ≠ 0 := h0.ne'
    have h3 : (c i + q) / c 0 * c 0 = c i + q := div_mul_cancel₀ _ h2
    generalize (c i + q) / c 0 = x at h3 ⊢
    apply mul_right_cancel₀ h2
    linear_combination (c i - q - x * c 0) * h3 - h1

/-- `x ↦ x + 1/x` is increasing on `[1, ∞)`, in the form used for the new cosines. -/
theorem lk_cos_grow (g c C t r : ℝ) (hg : 0 < g) (ht : 1 ≤ t) (htr : t ≤ r)
    (h1 : 2 * c * t = g * (1 + t ^ 2)) (h2 : 2 * C * r = g * (1 + r ^ 2)) : c ≤ C := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have h3 : 0 ≤ g * ((r - t) * (r * t - 1)) :=
    mul_nonneg hg.le (mul_nonneg (sub_nonneg.2 htr) (by nlinarith))
  have h4 : C * (2 * r * t) - c * (2 * r * t) = g * ((r - t) * (r * t - 1)) := by
    linear_combination t * h2 - r * h1
  have h5 : c * (2 * r * t) ≤ C * (2 * r * t) := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- **Frame lemma.** Replace `P` by `P V` and take `B` with `diag t P V = B diag r`. Then
`X P V` and `Y B` are again in principal position, with larger cosines. -/
theorem lk_frame_full {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (c t : Fin 3 → ℝ) (hXY : Xᴴ * Y = lkD c) (h0 : 0 < c 0) (ht : Monotone t)
    (ht1 : ∀ i, 1 ≤ t i) (hct : ∀ i, 2 * c i * t i = c 0 * (1 + t i ^ 2)) {m : ℕ} (P : LkM 3 m)
    (hP : Pᴴ * P = 1) : ∃ (V : LkM m m) (r : Fin m → ℝ) (B : LkM 3 m) (C : Fin m → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Bᴴ * B = 1 ∧ lkD t * (P * V) = B * lkD r ∧ (∀ j, 1 ≤ r j) ∧
      (P * V)ᴴ * (P * V) = 1 ∧ (X * (P * V))ᴴ * (X * (P * V)) = 1 ∧ (Y * B)ᴴ * (Y * B) = 1 ∧
      (X * (P * V))ᴴ * (Y * B) = lkD C ∧ (∀ j, C j ≤ 1) ∧
      (∀ j, 2 * C j * r j = c 0 * (1 + r j ^ 2)) ∧
      ∀ (j : Fin m) (h : (j : ℕ) < 3), c ⟨j, h⟩ ≤ C j := by
  obtain ⟨V, r, B, hV1, hV2, hB, htB, hr1, htr⟩ := lk_frame t ht ht1 P hP
  have hW : (P * V)ᴴ * (P * V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hV1]
  have hXW : (X * (P * V))ᴴ * (X * (P * V)) = 1 := by
    rw [conjTranspose_mul X, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hW]
  have hYB : (Y * B)ᴴ * (Y * B) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, hY, Matrix.one_mul, hB]
  have hrne : ∀ j, r j ≠ 0 := fun j => (zero_lt_one.trans_le (hr1 j)).ne'
  have hBeq : B = lkD t * (P * V) * lkD fun j => (r j)⁻¹ := by
    rw [htB, Matrix.mul_assoc, lkD_mul, lkD_one _ fun j => mul_inv_cancel₀ (hrne j),
      Matrix.mul_one]
  have hct' : lkD c * lkD t = ((c 0 / 2 : ℝ) : ℂ) • (1 + lkD t * lkD t) := by
    rw [lkD_mul, lkD_mul]
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, lkD_app,
        lkD_app, smul_eq_mul]
      have h1 : c i * t i = c 0 / 2 * (1 + t i * t i) := by linear_combination hct i / 2
      rw [h1]
      push_cast
      ring
    · rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne h, lkD_ne _ h,
        lkD_ne _ h, add_zero, smul_zero]
  have htt : (P * V)ᴴ * (lkD t * lkD t) * (P * V) = lkD fun j => r j * r j := by
    have h1 : (P * V)ᴴ * (lkD t * lkD t) * (P * V) =
        (lkD t * (P * V))ᴴ * (lkD t * (P * V)) := by
      rw [conjTranspose_mul (lkD t), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, htB, conjTranspose_mul, lkD_star, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB,
      Matrix.one_mul, lkD_mul]
  have hC : (X * (P * V))ᴴ * (Y * B) =
      lkD fun j => c 0 / 2 * (1 + r j * r j) * (r j)⁻¹ := by
    have h1 : (X * (P * V))ᴴ * (Y * B) =
        (P * V)ᴴ * ((Xᴴ * Y) * B) := by
      rw [conjTranspose_mul X]
      simp only [Matrix.mul_assoc]
    have h2 : (P * V)ᴴ * (lkD c * (lkD t * (P * V) * lkD fun j => (r j)⁻¹)) =
        (P * V)ᴴ * (lkD c * lkD t) * (P * V) * lkD fun j => (r j)⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hXY, hBeq, h2, hct', Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.add_mul, hW, htt, Matrix.smul_mul]
    ext i j
    rw [Matrix.smul_apply, mul_diagonal, Matrix.add_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, lkD_app, lkD_app]
      push_cast
      ring
    · rw [Matrix.one_apply_ne h, lkD_ne _ h, lkD_ne _ h]
      ring
  have hCr : ∀ j, 2 * (c 0 / 2 * (1 + r j * r j) * (r j)⁻¹) * r j = c 0 * (1 + r j ^ 2) := by
    intro j
    have h1 : (r j)⁻¹ * r j = 1 := inv_mul_cancel₀ (hrne j)
    linear_combination (c 0 * (1 + r j * r j)) * h1
  exact ⟨V, r, B, _, hV1, hV2, hB, htB, hr1, hW, hXW, hYB, hC, lk_cos_le _ _ _ hXW hYB hC, hCr,
    fun j h => lk_cos_grow (c 0) _ _ (t ⟨j, h⟩) (r j) h0 (ht1 _) (htr j h) (hct _) (hCr j)⟩

/-! ## 10. The levels m = 1, 2 in principal bases with `c 0 > 0` -/

/-- The sines, as a decreasing sequence. -/
noncomputable def lkTau (c : Fin 3 → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (1 - (if h : j < 3 then c ⟨j, h⟩ else 1) ^ 2)

theorem lkTau_of_lt (c : Fin 3 → ℝ) (j : ℕ) (h : j < 3) :
    lkTau c j = Real.sqrt (1 - c ⟨j, h⟩ ^ 2) := by
  unfold lkTau
  rw [dif_pos h]

theorem lkTau_nonneg (c : Fin 3 → ℝ) (j : ℕ) : 0 ≤ lkTau c j := Real.sqrt_nonneg _

theorem lkTau_antitone (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) : Antitone (lkTau c) := by
  intro i j hij
  unfold lkTau
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  by_cases hj : j < 3
  · have hi : i < 3 := hij.trans_lt hj
    rw [dif_pos hj, dif_pos hi]
    exact pow_le_pow_left₀ (hc0 _) (hc (Fin.mk_le_mk.2 hij)) 2
  · rw [dif_neg hj]
    by_cases hi : i < 3
    · rw [dif_pos hi]
      exact pow_le_pow_left₀ (hc0 _) (hc1 _) 2
    · rw [dif_neg hi]

theorem lk_sines_tau {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (j : ℕ) (hj : j < 3) :
    (sines X Y hM).getD j 0 = lkTau c j := by
  rw [lkTau_of_lt c j hj]
  exact lk_sines_principal X Y c hc hc0 hXY hM ⟨j, hj⟩

theorem lk_trace_mul {d p : ℕ} (A : LkM d d) (X : LkM d 3) (a : LkM 3 p) :
    (X * a)ᴴ * A * (X * a) = aᴴ * (Xᴴ * A * X) * a := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Changes of one sign.** -/
theorem lk_same_sign {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (I : Finset (Fin 3)) (m : ℕ) (hI : I.card = m) (hmd : 2 * m ≤ d) :
    ∑ i ∈ I, ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hm3 : m ≤ 3 := by
    rw [← hI]
    exact (Finset.card_le_univ I).trans (by rw [Fintype.card_fin])
  obtain ⟨t, htm, ht1, hct⟩ := lk_mult c hc h0
  obtain ⟨a, ha, htrans⟩ := lk_transport _ _ hXA hYA t
    (fun i => zero_lt_one.trans_le (ht1 i)) I m hI
  obtain ⟨V, r, B, C, hV1, hV2, hB, htB, -, -, hXW, hYB, hC, -, -, hcC⟩ :=
    lk_frame_full X Y hX hY c t hXY h0 htm ht1 hct a ha
  have h1 := htrans B hB ⟨lkD r * Vᴴ, by
    rw [← Matrix.mul_assoc, ← htB, Matrix.mul_assoc, Matrix.mul_assoc a, hV2, Matrix.mul_one]⟩
  have h2 : ((X * (a * V))ᴴ * A * (X * (a * V))).trace = (aᴴ * (Xᴴ * A * X) * a).trace := by
    have h3 : (X * (a * V))ᴴ * A * (X * (a * V)) =
        Vᴴ * (aᴴ * (Xᴴ * A * X) * a * V) := by
      rw [lk_trace_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc _ V, hV2, Matrix.mul_one]
  have hcomp : ∀ e, e < m → ∀ i : Fin m, e ≤ (i : ℕ) → ∀ he : e < 3, c ⟨e, he⟩ ≤ C i :=
    fun e _ i hei he => (hc (Fin.mk_le_mk.2 hei)).trans (hcC i (i.2.trans_le hm3))
  have h4 := lk_traceT A hA (X * (a * V)) (Y * B) hmd (by rw [hXW, hYB]) (lkTau c)
    (lkTau_antitone c hc hc0 hc1) (lkTau_nonneg c)
    (fun e he => by
      rw [lkTau_of_lt c e (he.trans_le hm3)]
      exact lk_same _ _ hXW hYB C hC _ (hc0 _) (hc1 _) e he
        fun i hi => hcomp e he i hi (he.trans_le hm3))
    (fun e he => by
      rw [lkTau_of_lt c e (he.trans_le hm3)]
      exact lk_same _ _ hYB hXW C (lk_cos_symm _ _ C hC) _ (hc0 _) (hc1 _) e he
        fun i hi => hcomp e he i hi (he.trans_le hm3))
  rw [h2, lk_trace_mul] at h4
  exact h1.trans h4

/-- Normalisation of a nonzero vector. -/
theorem lk_unit {ι : Type*} [Fintype ι] (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ (r : ℝ) (w : ι → ℂ), 0 < r ∧ lkN w = 1 ∧ v = (r : ℂ) • w := by
  have h1 := lkN_pos v hv
  have h2 : 0 < Real.sqrt (lkN v) := Real.sqrt_pos.2 h1
  refine ⟨Real.sqrt (lkN v), (((Real.sqrt (lkN v))⁻¹ : ℝ) : ℂ) • v, h2, ?_, ?_⟩
  · have h3 := Real.sq_sqrt h1.le
    rw [lkN_smul]
    generalize Real.sqrt (lkN v) = s at h2 h3 ⊢
    rw [← h3, ← mul_pow, inv_mul_cancel₀ h2.ne', one_pow]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h2.ne', Complex.ofReal_one, one_smul]

theorem lk_diag_ne {t : Fin 3 → ℝ} (ht : ∀ i, 0 < t i) (v : Fin 3 → ℂ) (hv : lkN v = 1) :
    lkD t *ᵥ v ≠ 0 := by
  intro h
  have h1 : v = 0 := by
    funext i
    have h2 := congrFun h i
    rw [mulVec_diagonal] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (ht i).ne')
  rw [h1, lkN_zero] at hv
  exact zero_ne_one hv

/-- Both levels of the mixed case in dimension two. -/
theorem lk_mixed_levels {d : ℕ} (hd : 4 ≤ d) (X Y : LkM d 2) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (C : Fin 2 → ℝ) (hXY : Xᴴ * Y = lkD C) (hC1 : ∀ i, C i ≤ 1) (r : Fin 2 → ℝ)
    (hr : ∀ i, 1 ≤ r i) (c0 c1 : ℝ) (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hc1 : 0 ≤ c1)
    (hCr : ∀ i, 2 * C i * r i = c0 * (1 + r i ^ 2)) (hcC : c1 ≤ C 1)
    (a b a' b' : Fin 2 → ℂ) (ha : lkN a = 1) (hb : lkN b = 1) (ha' : lkN a' = 1)
    (hb' : lkN b' = 1) (ma mb : ℝ) (hmb0 : mb ≠ 0) (hma : (ma : ℂ) • a' = lkD r *ᵥ a)
    (hmb : (mb : ℂ) • b' = lkD r *ᵥ b) :
    (eigs _ (lk_gram_diff_herm (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)))).getD 0 0 ≤
      Real.sqrt (1 - c0 ^ 2) ∧
    (eigs _ (lk_gram_diff_herm (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)))).getD 1 0 ≤
      Real.sqrt (1 - c1 ^ 2) := by
  have hr0 : ∀ i, 0 < r i := fun i => zero_lt_one.trans_le (hr i)
  constructor
  · have hs := Real.sqrt_nonneg (1 - c0 ^ 2)
    have hcs := lk_sqrt_sq c0 hc0.le hc01
    generalize Real.sqrt (1 - c0 ^ 2) = sig at hs hcs ⊢
    obtain ⟨k, -, k1, k2, k3⟩ := lk_kappa c0 sig hc0.le hs hcs
    have htop : Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) =
        Module.finrank ℂ (Fin 2 → ℂ) := by rw [finrank_top]
    exact lk_mixed X Y hX hY C hXY hC1 r (fun i => (hr0 i).le) a b a' b' ha hb ha' hb' ma mb hmb0
      hma hmb c0 sig k hc0.le hs k1 k2 k3 ⊤ 0 (by omega)
      (by rw [htop, Module.finrank_fin_fun, zero_add]) (fun s _ i => Or.inl (hCr i))
  · have hC0 : 0 ≤ C 1 := hc1.trans hcC
    have hs := Real.sqrt_nonneg (1 - C 1 ^ 2)
    have hcs := lk_sqrt_sq (C 1) hC0 (hC1 1)
    have hle : Real.sqrt (1 - C 1 ^ 2) ≤ Real.sqrt (1 - c1 ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hc1 hcC 2) 1)
    refine le_trans ?_ hle
    generalize Real.sqrt (1 - C 1 ^ 2) = sig at hs hcs ⊢
    obtain ⟨k, -, k1, k2, k3⟩ := lk_kappa (C 1) sig hC0 hs hcs
    have hr1 : r 1 ≠ 0 := (hr0 1).ne'
    have hscale : ∀ (x y : Fin 2 → ℂ) (μ : ℝ), (μ : ℂ) • y = lkD r *ᵥ x →
        ((μ / r 1 : ℝ) : ℂ) • y = lkD (fun i => r i / r 1) *ᵥ x := by
      intro x y μ h
      funext i
      have h1 := congrFun h i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_div]
      linear_combination ((r 1 : ℂ))⁻¹ * h1
    have hdim := lk_ker_dim (fun _ : Fin 1 =>
      (a 0 • (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) -
        ((k : ℂ) * b 0) • (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)))
    rw [Module.finrank_fin_fun, Fintype.card_fin] at hdim
    refine lk_mixed X Y hX hY C hXY hC1 (fun i => r i / r 1)
      (fun i => (div_pos (hr0 i) (hr0 1)).le) a b a' b' ha hb ha' hb' (ma / r 1) (mb / r 1)
      (div_ne_zero hmb0 hr1) (hscale a a' ma hma) (hscale b b' mb hmb) (C 1) sig k hC0 hs k1 k2 k3
      _ 1 (by omega) hdim ?_
    intro s hsS
    refine Fin.forall_fin_two.2 ⟨Or.inr ?_, Or.inl ?_⟩
    · have h1 : a 0 * s 0 - ((k : ℂ) * b 0) * s 1 = 0 :=
        congrFun (LinearMap.mem_ker.1 hsS) (0 : Fin 1)
      linear_combination h1
    · show 2 * C 1 * (r 1 / r 1) = C 1 * (1 + (r 1 / r 1) ^ 2)
      rw [div_self hr1]
      ring

/-- **Changes of opposite signs**, two indices. -/
theorem lk_mixed_sign {d : ℕ} (hd : 4 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (i j : Fin 3) :
    ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) +
      ((eigs _ hYA).getD (j : ℕ) 0 - (eigs _ hXA).getD (j : ℕ) 0) ≤
      ∑ l ∈ Finset.range 2, spread A hA (l + 1) * lkTau c l := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨t, htm, ht1, hct⟩ := lk_mult c hc h0
  have ht0 : ∀ i, 0 < t i := fun i => zero_lt_one.trans_le (ht1 i)
  obtain ⟨a, ha, hta⟩ := lk_transport_one _ _ hXA hYA t ht0 i
  obtain ⟨b', hb', htb⟩ := lk_transport_one _ _ hYA hXA (fun i => (t i)⁻¹)
    (fun i => inv_pos.2 (ht0 i)) j
  obtain ⟨ma, a', hma0, ha', hma⟩ := lk_unit _ (lk_diag_ne ht0 a ha)
  obtain ⟨ρ, b, hρ0, hb, hρ⟩ := lk_unit _ (lk_diag_ne (fun i => inv_pos.2 (ht0 i)) b' hb')
  have h1 := hta a' ma ha' hma
  have h2 := htb b ρ hb hρ
  have hmb : lkD t *ᵥ b = ((ρ⁻¹ : ℝ) : ℂ) • b' := by
    have h3 : lkD t *ᵥ ((ρ : ℂ) • b) = b' := by
      rw [← hρ, mulVec_mulVec, lkD_mul, lkD_one _ fun i => mul_inv_cancel₀ (ht0 i).ne',
        one_mulVec]
    rw [← h3, mulVec_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ0.ne',
      Complex.ofReal_one, one_smul]
  -- a plane that contains `a` and `b`
  obtain ⟨P, hP, hPW⟩ := lk_compress (n := 2) (lkTwo a b) (by rw [Fintype.card_fin]) (by norm_num)
  obtain ⟨V, r, B, C, hV1, hV2, hB, htB, hr1, hW, hXW, hYB, hC, hC1, hCr, hcC⟩ :=
    lk_frame_full X Y hX hY c t hXY h0 htm ht1 hct P hP
  have hWW : ∀ x : Fin 3 → ℂ, P *ᵥ (Pᴴ *ᵥ x) = x → (P * V) *ᵥ ((P * V)ᴴ *ᵥ x) = x := by
    intro x hx
    have h3 : (P * V) * (P * V)ᴴ = P * Pᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul]
    rw [mulVec_mulVec, h3, ← mulVec_mulVec, hx]
  have hcolu : ∀ (x y : Fin 3 → ℂ) (s : Fin 2), P * (Pᴴ * lkTwo x y) = lkTwo x y →
      P *ᵥ (Pᴴ *ᵥ fun l => lkTwo x y l s) = fun l => lkTwo x y l s := by
    intro x y s h
    funext l
    have h3 := congrFun (congrFun h l) s
    rw [Matrix.mul_apply] at h3
    exact h3
  have hPa : (P * V) *ᵥ ((P * V)ᴴ *ᵥ a) = a := hWW a (hcolu a b 0 hPW)
  have hPb : (P * V) *ᵥ ((P * V)ᴴ *ᵥ b) = b := hWW b (hcolu a b 1 hPW)
  have hrange : ∀ (x x' : Fin 3 → ℂ) (μ : ℝ), μ ≠ 0 → (P * V) *ᵥ ((P * V)ᴴ *ᵥ x) = x →
      lkD t *ᵥ x = (μ : ℂ) • x' → (μ : ℂ) • (Bᴴ *ᵥ x') = lkD r *ᵥ ((P * V)ᴴ *ᵥ x) ∧
        B *ᵥ (Bᴴ *ᵥ x') = x' := by
    intro x x' μ hμ hx hxx
    have h3 : (μ : ℂ) • x' = B *ᵥ (lkD r *ᵥ ((P * V)ᴴ *ᵥ x)) := by
      rw [← hxx, mulVec_mulVec, ← htB, ← mulVec_mulVec, hx]
    have h4 : (μ : ℂ) • (Bᴴ *ᵥ x') = lkD r *ᵥ ((P * V)ᴴ *ᵥ x) := by
      rw [← mulVec_smul, h3, mulVec_mulVec, hB, one_mulVec]
    refine ⟨h4, ?_⟩
    have h5 : (μ : ℂ) • (B *ᵥ (Bᴴ *ᵥ x')) = (μ : ℂ) • x' := by rw [← mulVec_smul, h4, h3]
    have h6 := congrArg (fun v => ((μ : ℂ))⁻¹ • v) h5
    simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hμ), one_smul] at h6
    exact h6
  obtain ⟨ea, fa⟩ := hrange a a' ma hma0.ne' hPa hma
  obtain ⟨eb, fb⟩ := hrange b b' ρ⁻¹ (inv_ne_zero hρ0.ne') hPb hmb
  have nα : lkN ((P * V)ᴴ *ᵥ a) = 1 := by rw [← lk_iso (P * V) hW, hPa, ha]
  have nβ : lkN ((P * V)ᴴ *ᵥ b) = 1 := by rw [← lk_iso (P * V) hW, hPb, hb]
  have nα' : lkN (Bᴴ *ᵥ a') = 1 := by rw [← lk_iso B hB, fa, ha']
  have nβ' : lkN (Bᴴ *ᵥ b') = 1 := by rw [← lk_iso B hB, fb, hb']
  have e1 : (X * (P * V)) *ᵥ ((P * V)ᴴ *ᵥ a) = X *ᵥ a := by rw [← mulVec_mulVec, hPa]
  have e2 : (X * (P * V)) *ᵥ ((P * V)ᴴ *ᵥ b) = X *ᵥ b := by rw [← mulVec_mulVec, hPb]
  have e3 : (Y * B) *ᵥ (Bᴴ *ᵥ a') = Y *ᵥ a' := by rw [← mulVec_mulVec, fa]
  have e4 : (Y * B) *ᵥ (Bᴴ *ᵥ b') = Y *ᵥ b' := by rw [← mulVec_mulVec, fb]
  obtain ⟨g0, g1⟩ := lk_mixed_levels hd (X * (P * V)) (Y * B) hXW hYB C hC hC1 r hr1 (c 0) (c 1) h0
    (hc1 0) (hc0 1) hCr (hcC 1 (by norm_num)) _ _ _ _ nα nβ nα' nβ' ma ρ⁻¹
    (inv_ne_zero hρ0.ne') ea eb
  obtain ⟨g0', g1'⟩ := lk_mixed_levels hd (X * (P * V)) (Y * B) hXW hYB C hC hC1 r hr1 (c 0) (c 1)
    h0 (hc1 0) (hc0 1) hCr (hcC 1 (by norm_num)) _ _ _ _ nβ nα nβ' nα' ρ⁻¹ ma hma0.ne' eb ea
  simp only [e1, e2, e3, e4] at g0 g1 g0' g1'
  have hswap : lkTwo (Y *ᵥ a') (X *ᵥ b) * (lkTwo (Y *ᵥ a') (X *ᵥ b))ᴴ -
      lkTwo (X *ᵥ a) (Y *ᵥ b') * (lkTwo (X *ᵥ a) (Y *ᵥ b'))ᴴ =
      lkTwo (X *ᵥ b) (Y *ᵥ a') * (lkTwo (X *ᵥ b) (Y *ᵥ a'))ᴴ -
      lkTwo (Y *ᵥ b') (X *ᵥ a) * (lkTwo (Y *ᵥ b') (X *ᵥ a))ᴴ := by
    rw [lkTwo_gram (Y *ᵥ a'), lkTwo_gram (X *ᵥ a)]
  have hform : ∀ (Z : LkM d 3) (x : Fin 3 → ℂ),
      lkR (Z *ᵥ x) (A *ᵥ (Z *ᵥ x)) = lkR x ((Zᴴ * A * Z) *ᵥ x) := by
    intro Z x
    exact (congrArg Complex.re (sp_compress Z A x)).symm
  have htr1 : ∀ u w : Fin d → ℂ, lkN u = 1 → lkN w = 1 →
      ((lkTwo u w)ᴴ * lkTwo u w).trace = 2 := by
    intro u w hu hw
    have h3 : ∀ x : Fin d → ℂ, lkN x = 1 → star x ⬝ᵥ x = 1 := by
      intro x hx
      have h4 : star x ⬝ᵥ x = ((∑ l, ‖x l‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun l _ => sp_star_mul (x l)
      have h5 : (∑ l, ‖x l‖ ^ 2 : ℝ) = 1 := by
        rw [← sp_norm_dot]
        exact hx
      rw [h4, h5, Complex.ofReal_one]
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    have h6 := h3 u hu
    have h7 := h3 w hw
    have h8 : star u ⬝ᵥ u + star w ⬝ᵥ w = 2 := by
      rw [h6, h7]
      norm_num
    exact h8
  have h5 := lk_traceT A hA (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)) (by omega)
    (by
      rw [htr1 _ _ ((lk_iso X hX a).trans ha) ((lk_iso Y hY b').trans hb'),
        htr1 _ _ ((lk_iso Y hY a').trans ha') ((lk_iso X hX b).trans hb)])
    (lkTau c) (lkTau_antitone c hc hc0 hc1) (lkTau_nonneg c)
    (fun e he => by
      interval_cases e
      · rw [lkTau_of_lt c 0 (by norm_num)]
        exact g0
      · rw [lkTau_of_lt c 1 (by norm_num)]
        exact g1)
    (fun e he => by
      rw [lk_eigs_congr hswap _ (lk_gram_diff_herm _ _)]
      interval_cases e
      · rw [lkTau_of_lt c 0 (by norm_num)]
        exact g0'
      · rw [lkTau_of_lt c 1 (by norm_num)]
        exact g1')
  rw [lkTwo_trace, lkTwo_trace, hform, hform, hform, hform] at h5
  linarith

/-- In dimension 3 all frames are unitary and nothing changes. -/
theorem lk_dim_three (A : LkM 3 3) (hA : A.IsHermitian) (X : LkM 3 3) (hX : Xᴴ * X = 1)
    (hXA : (Xᴴ * A * X).IsHermitian) (i : ℕ) (hi : i < 3) :
    (eigs _ hXA).getD i 0 = (eigs A hA).getD i 0 :=
  lk_eigs_unitary A X hX (mul_eq_one_comm.1 hX) hA hXA i hi

/-- Levels 1 and 2 in principal bases with positive cosines. -/
theorem lk_level {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (I : Finset (Fin 3)) (hI : I.card = m) :
    ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
  have h3 := three_le_of_isometry X hX
  have hYX := lk_cos_symm X Y c hXY
  rcases hm with rfl | rfl
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hI
    have h1 := lk_same_sign A hA X Y hX hY c hc h0 hXY hXA hYA {i} 1 hI (by omega)
    have h2 := lk_same_sign A hA Y X hY hX c hc h0 hYX hYA hXA {i} 1 hI (by omega)
    rw [Finset.sum_singleton] at h1 h2 ⊢
    exact abs_le.2 ⟨by linarith, h1⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hI
    by_cases hd : 4 ≤ d
    · have h1 := lk_same_sign A hA X Y hX hY c hc h0 hXY hXA hYA {i, j} 2 hI (by omega)
      have h2 := lk_same_sign A hA Y X hY hX c hc h0 hYX hYA hXA {i, j} 2 hI (by omega)
      have h4 := lk_mixed_sign hd A hA X Y hX hY c hc h0 hXY hXA hYA i j
      have h5 := lk_mixed_sign hd A hA X Y hX hY c hc h0 hXY hXA hYA j i
      rw [Finset.sum_pair hij] at h1 h2 ⊢
      rcases abs_cases ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) with
        ⟨e1, -⟩ | ⟨e1, -⟩ <;>
      rcases abs_cases ((eigs _ hXA).getD (j : ℕ) 0 - (eigs _ hYA).getD (j : ℕ) 0) with
        ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      rw [e1, e2] <;> linarith
    · obtain rfl : d = 3 := by omega
      have hz : ∀ l : Fin 3, |(eigs _ hXA).getD (l : ℕ) 0 - (eigs _ hYA).getD (l : ℕ) 0| = 0 := by
        intro l
        rw [lk_dim_three A hA X hX hXA l l.2, lk_dim_three A hA Y hY hYA l l.2, sub_self, abs_zero]
      rw [Finset.sum_congr rfl fun l _ => hz l, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (sp_spread_nonneg A hA _) (lkTau_nonneg c l)

/-! ## 11. Continuity of the eigenvalues and the limit `c 0 → 0` -/

theorem lk_entry_bound {n : ℕ} (M : LkM n n) (v : Fin n → ℂ) :
    |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ (∑ i, ∑ j, ‖M i j‖) * (star v ⬝ᵥ v).re := by
  have hv : ∀ i j, ‖v i‖ * ‖v j‖ ≤ (star v ⬝ᵥ v).re := by
    intro i j
    rw [sp_norm_dot]
    have h1 := Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ j)
    have h1' : ‖v i‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := h1
    have h2' : ‖v j‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := h2
    nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
  have h1 : star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, star (v i) * (M i j * v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show star (v i) * ∑ j, M i j * v j = _
    rw [Finset.mul_sum]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h2 := mul_le_mul_of_nonneg_left (hv i j) (norm_nonneg (M i j))
  linarith

/-- Ordered eigenvalues are continuous. -/
theorem lk_eigs_cont {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) (i : ℕ) (hi : i < n) :
    Continuous fun x => (eigs (f x) (hH x)).getD i 0 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hg : Continuous fun y => ∑ i, ∑ j, ‖(f y - f x) i j‖ :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hf.sub continuous_const).matrix_elem a b).norm
  have hg0 : ∑ i, ∑ j, ‖(f x - f x) i j‖ = 0 := by
    simp only [sub_self, Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
  have hlim : Filter.Tendsto (fun y => ∑ i, ∑ j, ‖(f y - f x) i j‖) (nhds x) (nhds 0) := by
    have h := hg.tendsto x
    rw [hg0] at h
    exact h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun y => dist_nonneg) (fun y => ?_) hlim)
  rw [Real.dist_eq]
  exact weyl_proved (f y) (f x) (hH y) (hH x) _ (fun v => lk_entry_bound _ v) i hi

/-- The rotated frame: `(Y + |e| X) / √(1 + 2 |e| c + e²)`. -/
noncomputable def lkTilt {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (e : ℝ) : LkM d 3 :=
  (Y + ((|e| : ℝ) : ℂ) • X) * lkD fun i => (Real.sqrt (1 + 2 * |e| * c i + |e| ^ 2))⁻¹

theorem lkTilt_cont {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i) :
    Continuous (lkTilt X Y c) := by
  show Continuous fun e : ℝ => (Y + ((|e| : ℝ) : ℂ) • X) *
    lkD fun i => (Real.sqrt (1 + 2 * |e| * c i + |e| ^ 2))⁻¹
  refine Continuous.matrix_mul ?_ (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
  · exact continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_abs).smul continuous_const)
  · have h1 : Continuous fun e : ℝ => Real.sqrt (1 + 2 * |e| * c i + |e| ^ 2) := by fun_prop
    refine Complex.continuous_ofReal.comp (h1.inv₀ fun e => ?_)
    have h2 : 0 < 1 + 2 * |e| * c i + |e| ^ 2 := by
      have := mul_nonneg (abs_nonneg e) (hc0 i)
      nlinarith [sq_nonneg |e|]
    exact (Real.sqrt_pos.2 h2).ne'

theorem lkTilt_zero {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) : lkTilt X Y c 0 = Y := by
  have hs : ∀ i, (Real.sqrt (1 + 2 * |(0 : ℝ)| * c i + |(0 : ℝ)| ^ 2))⁻¹ = 1 := by
    intro i
    rw [abs_zero, show (1 : ℝ) + 2 * 0 * c i + 0 ^ 2 = 1 by ring, Real.sqrt_one, inv_one]
  unfold lkTilt
  rw [lkD_one _ hs, Matrix.mul_one, abs_zero, Complex.ofReal_zero, zero_smul, add_zero]

/-- The rotated frame is orthonormal, principal, and its cosines are larger. -/
theorem lk_tilt {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hXY : Xᴴ * Y = lkD c) (e : ℝ)
    (he : e ≠ 0) : ∃ c' : Fin 3 → ℝ, (lkTilt X Y c e)ᴴ * lkTilt X Y c e = 1 ∧
      Xᴴ * lkTilt X Y c e = lkD c' ∧ Monotone c' ∧ 0 < c' 0 ∧ ∀ i, c i ≤ c' i := by
  have hYX := lk_cos_symm X Y c hXY
  have hx : 0 < |e| := abs_pos.2 he
  unfold lkTilt
  generalize |e| = x at hx ⊢
  have hN : ∀ i, 0 < 1 + 2 * x * c i + x ^ 2 := by
    intro i
    have := mul_nonneg hx.le (hc0 i)
    nlinarith [sq_nonneg x]
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, ∀ i, n i = Real.sqrt (1 + 2 * x * c i + x ^ 2) :=
    ⟨_, fun i => rfl⟩
  have hn2 : ∀ i, n i ^ 2 = 1 + 2 * x * c i + x ^ 2 := fun i => by
    rw [hn i, Real.sq_sqrt (hN i).le]
  have hn0 : ∀ i, 0 < n i := fun i => by
    rw [hn i]
    exact Real.sqrt_pos.2 (hN i)
  have hfun : (fun i => (Real.sqrt (1 + 2 * x * c i + x ^ 2))⁻¹) = fun i => (n i)⁻¹ :=
    funext fun i => by rw [hn i]
  rw [hfun]
  have hsq : ∀ i, ((x + c i) * (n i)⁻¹) ^ 2 = 1 - (1 - c i ^ 2) / (1 + 2 * x * c i + x ^ 2) := by
    intro i
    have h1 := (hN i).ne'
    rw [mul_pow, inv_pow, hn2 i, ← div_eq_mul_inv, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h1]
    ring
  have hnn : ∀ i, 0 ≤ (x + c i) * (n i)⁻¹ := fun i =>
    mul_nonneg (add_nonneg hx.le (hc0 i)) (inv_nonneg.2 (hn0 i).le)
  have hq : ∀ i, 0 ≤ 1 - c i ^ 2 := fun i => by nlinarith [hc0 i, hc1 i]
  refine ⟨fun i => (x + c i) * (n i)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (Y + (x : ℂ) • X)ᴴ * (Y + (x : ℂ) • X) = lkD fun i => n i ^ 2 := by
      have h2 : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
      rw [conjTranspose_add, conjTranspose_smul, h2, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hX, hY,
        hXY, hYX]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
          smul_eq_mul, hn2]
        push_cast
        ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, add_zero]
    rw [conjTranspose_mul, lkD_star, Matrix.mul_assoc, ← Matrix.mul_assoc (Y + (x : ℂ) • X)ᴴ, h1,
      lkD_mul, lkD_mul]
    refine lkD_one _ fun i => ?_
    have h3 := (hn0 i).ne'
    field_simp
  · rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, hX, hXY]
    ext i j
    rw [mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
        smul_eq_mul]
      push_cast
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, add_zero, zero_mul]
  · intro i j hij
    refine le_of_sq_le_sq ?_ (hnn j)
    show ((x + c i) * (n i)⁻¹) ^ 2 ≤ ((x + c j) * (n j)⁻¹) ^ 2
    rw [hsq i, hsq j]
    refine sub_le_sub_left ?_ 1
    have h1 := hc hij
    exact div_le_div₀ (hq i) (sub_le_sub_left (pow_le_pow_left₀ (hc0 i) h1 2) 1) (hN i)
      (by nlinarith [mul_le_mul_of_nonneg_left h1 hx.le])
  · exact mul_pos (add_pos_of_pos_of_nonneg hx (hc0 0)) (inv_pos.2 (hn0 0))
  · intro i
    refine le_of_sq_le_sq ?_ (hnn i)
    show c i ^ 2 ≤ ((x + c i) * (n i)⁻¹) ^ 2
    rw [hsq i]
    have h1 : (1 - c i ^ 2) / (1 + 2 * x * c i + x ^ 2) ≤ 1 - c i ^ 2 :=
      div_le_self (hq i) (by nlinarith [mul_nonneg hx.le (hc0 i), sq_nonneg x])
    linarith

/-- Levels 1 and 2 in principal bases. -/
theorem lk_level_all {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (I : Finset (Fin 3)) (hI : I.card = m) :
    ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hH : ∀ e, ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian := fun e =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hYc := lkTilt_cont X Y c hc0
  have hcont : Continuous fun e => ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 -
      (eigs _ (hH e)).getD (i : ℕ) 0| := by
    refine continuous_finsetSum _ fun i _ => (continuous_const.sub ?_).abs
    exact lk_eigs_cont (fun e => (lkTilt X Y c e)ᴴ * A * lkTilt X Y c e)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  have h0 : ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| =
      ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ (hH 0)).getD (i : ℕ) 0| := by
    rw [lk_eigs_congr (by rw [lkTilt_zero]) (hH 0) hYA]
  rw [h0]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := lk_tilt X Y hX hY c hc hc0 hc1 hXY e he
  refine (lk_level A hA X _ hX h1 c' h3 h4 h2 hXA (hH e) m hm I hI).trans ?_
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sp_spread_nonneg A hA _)
  unfold lkTau
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  by_cases hj : j < 3
  · rw [dif_pos hj, dif_pos hj]
    exact pow_le_pow_left₀ (hc0 _) (h5 _) 2
  · rw [dif_neg hj, dif_neg hj]

theorem lk_subset (m : ℕ) (hm : m = 1 ∨ m = 2) : SubsetBound 3 m := by
  intro d A X Y hA hX hY hM hXX hYY I hI
  obtain ⟨X', Y', c, hX', hY', hXY, hc, hc0, -, eX, eY, eS⟩ := lk_principal X Y hXX hYY
  have h1 := isHermitian_conjTranspose_mul_mul X' hA
  have h2 := isHermitian_conjTranspose_mul_mul Y' hA
  have h3 := isHermitian_conjTranspose_mul_self (X'ᴴ * Y')
  have h := lk_level_all A hA X' Y' hX' hY' c hc hc0 hXY h1 h2 m hm I hI
  have hl : ∑ i ∈ I, |(eigs _ hX).getD (i : ℕ) 0 - (eigs _ hY).getD (i : ℕ) 0| =
      ∑ i ∈ I, |(eigs _ h1).getD (i : ℕ) 0 - (eigs _ h2).getD (i : ℕ) 0| :=
    Finset.sum_congr rfl fun i _ => by rw [eX A hA h1 hX i i.2, eY A hA h2 hY i i.2]
  have hr : ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 =
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj3 : j < 3 := by
      have h4 := Finset.mem_range.1 hj
      rcases hm with rfl | rfl <;> omega
    rw [← eS h3 hM j hj3, lk_sines_tau X' Y' c hc hc0 hXY h3 j hj3]
  rw [hl, hr]
  exact h

/-- **Step 5, m = 1.** -/
theorem subsetBound_three_one_proved : SubsetBound 3 1 := lk_subset 1 (Or.inl rfl)

/-- **Step 5, m = 2.** -/
theorem subsetBound_three_two_proved : SubsetBound 3 2 := lk_subset 2 (Or.inr rfl)


end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.LinksA

section -- RitzK3.LinksB

/-
PARTIAL (k = 3 only). Compiles, no `sorry`.
Contents: LINK 2 (`extremiserExists_proved`). Helper names start with `lk`.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 13. LINK 2, tools: contractions and signed transport -/

/-- Hermitian contraction, through its quadratic form. -/
def LkC {n : ℕ} (M : LkM n n) : Prop := M.IsHermitian ∧ ∀ z, |lkR z (M *ᵥ z)| ≤ lkN z

theorem lk_smul_herm {n : ℕ} (t : ℝ) (E : LkM n n) (hE : E.IsHermitian) :
    ((t : ℂ) • E).IsHermitian := by
  have h2 : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  show ((t : ℂ) • E)ᴴ = (t : ℂ) • E
  rw [conjTranspose_smul, h2, hE.eq]

theorem lk_form_swap {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR s (M *ᵥ e) = lkR e (M *ᵥ s) := by
  rw [lkR_mulVec, hM.eq, lkR_comm]

theorem lk_form_add {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR (e + s) (M *ᵥ (e + s)) =
      lkR e (M *ᵥ e) + 2 * lkR e (M *ᵥ s) + lkR s (M *ᵥ s) := by
  have l : ∀ u v w : Fin n → ℂ, lkR (u + v) w = lkR u w + lkR v w := by
    intro u v w
    rw [lkR_comm (u + v) w, lkR_add, lkR_comm w u, lkR_comm w v]
  rw [mulVec_add, lkR_add, l, l, lk_form_swap M hM e s]
  ring

theorem lk_form_sub {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR (e - s) (M *ᵥ (e - s)) =
      lkR e (M *ᵥ e) - 2 * lkR e (M *ᵥ s) + lkR s (M *ᵥ s) := by
  have l : ∀ u v w : Fin n → ℂ, lkR (u - v) w = lkR u w - lkR v w := by
    intro u v w
    rw [lkR_comm (u - v) w, lkR_sub, lkR_comm w u, lkR_comm w v]
  rw [mulVec_sub, lkR_sub, l, l, lk_form_swap M hM e s]
  ring

/-- Polarisation: a Hermitian contraction as a bilinear form. -/
theorem lk_polar {n : ℕ} (M : LkM n n) (hM : LkC M) (e s : Fin n → ℂ) :
    lkR e (M *ᵥ s) ≤ (lkN e + lkN s) / 2 := by
  have h1 := (abs_le.1 (hM.2 (e + s))).2
  have h2 := (abs_le.1 (hM.2 (e - s))).1
  rw [lk_form_add M hM.1, lkN_add] at h1
  rw [lk_form_sub M hM.1, lkN_sub] at h2
  linarith

theorem lkC_neg {n : ℕ} (M : LkM n n) (hM : LkC M) : LkC (-M) := by
  refine ⟨hM.1.neg, fun z => ?_⟩
  rw [neg_mulVec, lkR_neg, abs_neg]
  exact hM.2 z

/-- The vector with the single entry `a` in place `i`. -/
theorem lk_pick {n : ℕ} (i : Fin n) (a : ℂ) (w : Fin n → ℂ) :
    lkR (fun k => if k = i then a else 0) w = (star a * w i).re := by
  have h : ∑ k, star (if k = i then a else 0) * w k = star a * w i := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  exact congrArg Complex.re h

theorem lk_pickN {n : ℕ} (i : Fin n) (a : ℂ) :
    lkN (fun k => if k = i then a else 0) = (star a * a).re := by
  have h := lk_pick i a fun k => if k = i then a else 0
  have h2 : (if i = i then a else 0) = a := if_pos rfl
  have h3 : lkN (fun k => if k = i then a else 0) = (star a * (if i = i then a else 0)).re := h
  rw [h3, h2]

theorem lk_pickM {n : ℕ} (M : LkM n n) (i j : Fin n) :
    (M *ᵥ fun k => if k = j then (1 : ℂ) else 0) i = M i j := by
  show ∑ k, M i k * (if k = j then (1 : ℂ) else 0) = M i j
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem lkC_entry {n : ℕ} (M : LkM n n) (hM : LkC M) (i j : Fin n) : ‖M i j‖ ≤ 2 := by
  have key : ∀ a : ℂ, (star a * a).re = 1 → (star a * M i j).re ≤ 1 := by
    intro a ha
    have h := lk_polar M hM (fun k => if k = i then a else 0) fun k => if k = j then (1 : ℂ) else 0
    rw [lk_pick, lk_pickN, lk_pickN, lk_pickM, ha, star_one, one_mul, Complex.one_re] at h
    linarith
  have k1 : (M i j).re ≤ 1 := by
    have h := key 1 (by simp)
    rw [star_one, one_mul] at h
    exact h
  have k2 : -(M i j).re ≤ 1 := by
    have h := key (-1) (by simp)
    rw [star_neg, star_one, neg_mul, one_mul, Complex.neg_re] at h
    exact h
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have k3 : (M i j).im ≤ 1 := by
    have h := key Complex.I (by rw [hI, neg_mul, Complex.I_mul_I, neg_neg, Complex.one_re])
    rw [hI, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h
    exact h
  have k4 : -(M i j).im ≤ 1 := by
    have h := key (-Complex.I) (by
      rw [star_neg, hI, neg_neg, mul_neg, Complex.I_mul_I, neg_neg, Complex.one_re])
    rw [star_neg, hI, neg_neg, Complex.I_mul_re] at h
    exact h
  have h1 : |(M i j).re| ≤ 1 := abs_le.2 ⟨by linarith, k1⟩
  have h2 : |(M i j).im| ≤ 1 := abs_le.2 ⟨by linarith, k3⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem lk_tr_frame {m : ℕ} (a : LkM 3 m) (H : LkM 3 3) :
    (a * aᴴ * H).trace = (aᴴ * H * a).trace := by
  rw [Matrix.mul_assoc a, trace_mul_comm a]

/-- **Signed transport**: one contraction serves all signs. -/
theorem lk_signed (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian) (e : Fin 3 → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) : ∃ M : LkM 3 3, LkC M ∧
      ∑ i : Fin 3, e i * ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) ≤
        (M * (H - K)).trace.re := by
  classical
  obtain ⟨a, ha, h1⟩ := lk_transport H K hH hK (fun _ => 1) (fun _ => one_pos)
    (Finset.univ.filter fun i => e i = 1) _ rfl
  obtain ⟨b, hb, h2⟩ := lk_transport K H hK hH (fun _ => 1) (fun _ => one_pos)
    (Finset.univ.filter fun i => ¬ e i = 1) _ rfl
  have h1' := h1 a ha ⟨1, by rw [lkD_one _ fun _ => rfl, Matrix.one_mul, Matrix.mul_one]⟩
  have h2' := h2 b hb ⟨1, by rw [lkD_one _ fun _ => rfl, Matrix.one_mul, Matrix.mul_one]⟩
  refine ⟨a * aᴴ - b * bᴴ,
    ⟨(isHermitian_mul_conjTranspose_self a).sub (isHermitian_mul_conjTranspose_self b),
      fun z => ?_⟩, ?_⟩
  · rw [sub_mulVec, lkR_sub, lk_gram, lk_gram]
    have n1 := lkN_nonneg (aᴴ *ᵥ z)
    have n2 := lkN_nonneg (bᴴ *ᵥ z)
    have b1 := lk_bessel a ha z
    have b2 := lk_bessel b hb z
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have s1 : ∑ i ∈ Finset.univ.filter (fun i => e i = 1),
        e i * ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) =
        ∑ i ∈ Finset.univ.filter (fun i => e i = 1),
          ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2, one_mul]
    have s2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ e i = 1),
        e i * ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) =
        ∑ i ∈ Finset.univ.filter (fun i => ¬ e i = 1),
          ((eigs K hK).getD (i : ℕ) 0 - (eigs H hH).getD (i : ℕ) 0) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(he i).resolve_left (Finset.mem_filter.1 hi).2]
        ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e i = 1), s1, s2,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      lk_tr_frame, lk_tr_frame, lk_tr_frame, lk_tr_frame, Complex.sub_re, Complex.sub_re,
      Complex.sub_re]
    linarith

theorem lk_sign (x : ℝ) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ |x| = e * x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, neg_one_mul]⟩

theorem lk_tr_move {d k : ℕ} (A : LkM d d) (X : LkM d k) (M : LkM k k) :
    (A * (X * M * Xᴴ)).trace = (M * (Xᴴ * A * X)).trace := by
  have h1 : A * (X * M * Xᴴ) = (A * X) * (M * Xᴴ) := by simp only [Matrix.mul_assoc]
  have h2 : (M * Xᴴ) * (A * X) = M * (Xᴴ * A * X) := by simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_comm, h2]

/-! ## 14. A crude bound with a constant that tends to 1

`F ≤ s₁τ₁ + s₂τ₂ + s₃τ₃` with `τᵢ = √(2 - 2cᵢ)`, the singular values of `X - Y`. -/

theorem lk_diag_le {n : ℕ} (a : Fin n → ℝ) (p : Fin n → ℂ) (G : ℝ)
    (h : ∀ i, p i = 0 ∨ a i ≤ G) : lkR p (lkD a *ᵥ p) ≤ G * lkN p := by
  have e : ∀ i, (lkD a *ᵥ p) i = (a i : ℂ) * p i := fun i => mulVec_diagonal _ _ i
  rw [lkR_sum, lkN_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [e i, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rcases h i with h | h
  · rw [h]
    simp
  · nlinarith [mul_le_mul_of_nonneg_right h
      (add_nonneg (sq_nonneg (p i).re) (sq_nonneg (p i).im))]

theorem lk_diag_ge {n : ℕ} (a : Fin n → ℝ) (p : Fin n → ℂ) (G : ℝ) (h : ∀ i, G ≤ a i) :
    G * lkN p ≤ lkR p (lkD a *ᵥ p) := by
  have h1 := lk_diag_le (fun i => -a i) p (-G) fun i => Or.inr (neg_le_neg (h i))
  rw [lkD_neg, neg_mulVec, lkR_neg] at h1
  linarith

theorem lk_norm_gram {d k : ℕ} (E : LkM d k) (p : Fin k → ℂ) :
    lkN (E *ᵥ p) = lkR p ((Eᴴ * E) *ᵥ p) := by
  show lkR (E *ᵥ p) (E *ᵥ p) = _
  rw [lkR_mulVec, mulVec_mulVec, lkR_comm]

/-- Weighted Bessel inequality for two orthogonal frames. -/
theorem lk_weight {d : ℕ} (E T : LkM d 3) (a b : Fin 3 → ℝ) (hE : Eᴴ * E = lkD a)
    (hT : Tᴴ * T = lkD b) (hET : Eᴴ * T = 0) (g : ℝ) (hg : 0 < g) (v : Fin d → ℂ)
    (ha : ∀ i, (Eᴴ *ᵥ v) i = 0 ∨ a i ≤ g ^ 2) (hb : ∀ i, b i ≤ 4) :
    lkN (Eᴴ *ᵥ v) / g ^ 2 + lkN (Tᴴ *ᵥ v) / 4 ≤ lkN v := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (g ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg2 : 0 < g ^ 2 := by positivity
  have hαg : α * g ^ 2 = 1 := by rw [hα]; exact inv_mul_cancel₀ hg2.ne'
  have h1 : lkR v (E *ᵥ (Eᴴ *ᵥ v)) = lkN (Eᴴ *ᵥ v) := lkR_mulVec E v _
  have h2 : lkR v (T *ᵥ (Tᴴ *ᵥ v)) = lkN (Tᴴ *ᵥ v) := lkR_mulVec T v _
  have h3 : lkN (E *ᵥ (Eᴴ *ᵥ v)) ≤ g ^ 2 * lkN (Eᴴ *ᵥ v) := by
    rw [lk_norm_gram, hE]
    exact lk_diag_le a _ _ ha
  have h4 : lkN (T *ᵥ (Tᴴ *ᵥ v)) ≤ 4 * lkN (Tᴴ *ᵥ v) := by
    rw [lk_norm_gram, hT]
    exact lk_diag_le b _ _ fun i => Or.inr (hb i)
  have h5 : lkR (E *ᵥ (Eᴴ *ᵥ v)) (T *ᵥ (Tᴴ *ᵥ v)) = 0 := by
    have h6 : Eᴴ *ᵥ (T *ᵥ (Tᴴ *ᵥ v)) = 0 := by rw [mulVec_mulVec, hET, zero_mulVec]
    have h7 : ∀ w : Fin 3 → ℂ, lkR w 0 = 0 := by
      intro w
      show (star w ⬝ᵥ (0 : Fin 3 → ℂ)).re = 0
      rw [dotProduct_zero, Complex.zero_re]
    rw [lkR_comm, lkR_mulVec, h6, lkR_comm, h7]
  have h8 := lkN_nonneg (v - ((α : ℂ) • (E *ᵥ (Eᴴ *ᵥ v)) + ((1 / 4 : ℝ) : ℂ) • (T *ᵥ (Tᴴ *ᵥ v))))
  have h9 : lkR ((α : ℂ) • (E *ᵥ (Eᴴ *ᵥ v))) (((1 / 4 : ℝ) : ℂ) • (T *ᵥ (Tᴴ *ᵥ v))) = 0 := by
    rw [lkR_smul, lkR_comm, lkR_smul, lkR_comm, h5, mul_zero, mul_zero]
  rw [lkN_sub, lkR_add, lkR_smul, lkR_smul, lkN_add, lkN_smul, lkN_smul, h9, h1, h2] at h8
  have h10 := mul_le_mul_of_nonneg_left h3 (sq_nonneg α)
  have h11 : α ^ 2 * (g ^ 2 * lkN (Eᴴ *ᵥ v)) = α * lkN (Eᴴ *ᵥ v) := by
    calc α ^ 2 * (g ^ 2 * lkN (Eᴴ *ᵥ v)) = α * (α * g ^ 2) * lkN (Eᴴ *ᵥ v) := by ring
      _ = α * lkN (Eᴴ *ᵥ v) := by rw [hαg, mul_one]
  rw [h11] at h10
  have h12 : lkN (Eᴴ *ᵥ v) / g ^ 2 = α * lkN (Eᴴ *ᵥ v) := by rw [hα, div_eq_inv_mul]
  rw [h12]
  linarith

theorem lk_sum_gram {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) :
    (X + Y)ᴴ * (X + Y) = lkD fun i => 2 + 2 * c i := by
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hX, hY, h,
    lk_cos_symm X Y c h]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.one_apply_eq, lkD_app]
    push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, lkD_ne _ hij]
    ring

theorem lk_cross_gram {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) : (X - Y)ᴴ * (X + Y) = 0 := by
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hX, hY, h,
    lk_cos_symm X Y c h, add_comm (lkD c) 1, sub_self]

/-- Eigenvalue `j` of `X M X* - Y M Y*` is at most `g` as soon as `2 - 2 cᵢ ≤ g²` for `i ≥ j`. -/
theorem lk_crude_level {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (c : Fin 3 → ℝ) (hXY : Xᴴ * Y = lkD c) (M : LkM 3 3) (hM : LkC M)
    (hD : (X * M * Xᴴ - Y * M * Yᴴ).IsHermitian) (j : ℕ) (hj : j < d) (g : ℝ) (hg : 0 < g)
    (hgj : ∀ i : Fin 3, j ≤ (i : ℕ) → 2 - 2 * c i ≤ g ^ 2) :
    (eigs _ hD).getD j 0 ≤ g := by
  refine lk_top_le (ι := {i : Fin 3 // (i : ℕ) < j}) _ hD (fun i => lkCo (X - Y)ᴴ i.1) g j hj ?_ ?_
  · have h := Fintype.card_le_of_injective
      (fun i : {i : Fin 3 // (i : ℕ) < j} => (⟨(i.1 : ℕ), i.2⟩ : Fin j))
      (fun a b hab => Subtype.ext (Fin.ext (Fin.mk.inj_iff.1 hab)))
    rw [Fintype.card_fin] at h
    exact h
  · intro v hv
    have hv' : ∀ i : Fin 3, (i : ℕ) < j → ((X - Y)ᴴ *ᵥ v) i = 0 := fun i hi => hv ⟨i, hi⟩
    have hc1 := lk_cos_le X Y c hX hY hXY
    have hw := lk_weight (X - Y) (X + Y) _ _ (lk_diff_gram X Y c hX hY hXY)
      (lk_sum_gram X Y c hX hY hXY) (lk_cross_gram X Y c hX hY hXY) g hg v
      (fun i => by
        by_cases hi : (i : ℕ) < j
        · exact Or.inl (hv' i hi)
        · exact Or.inr (hgj i (not_lt.1 hi)))
      (fun i => by
        have := hc1 i
        show 2 + 2 * c i ≤ 4
        linarith)
    have hform : lkR v ((X * M * Xᴴ - Y * M * Yᴴ) *ᵥ v) =
        lkR ((X - Y)ᴴ *ᵥ v) (M *ᵥ ((X + Y)ᴴ *ᵥ v)) := by
      have e1 : ∀ Z : LkM d 3, lkR v ((Z * M * Zᴴ) *ᵥ v) = lkR (Zᴴ *ᵥ v) (M *ᵥ (Zᴴ *ᵥ v)) := by
        intro Z
        rw [← mulVec_mulVec, ← mulVec_mulVec, lkR_mulVec]
      have l : ∀ u w z : Fin 3 → ℂ, lkR (u - w) z = lkR u z - lkR w z := by
        intro u w z
        rw [lkR_comm (u - w) z, lkR_sub, lkR_comm z u, lkR_comm z w]
      rw [sub_mulVec, lkR_sub, e1, e1, conjTranspose_sub, conjTranspose_add, sub_mulVec,
        add_mulVec, mulVec_add, lkR_add, l, l, lk_form_swap M hM.1 (Xᴴ *ᵥ v) (Yᴴ *ᵥ v)]
      ring
    have hp := lk_polar M hM (((2 / g : ℝ) : ℂ) • ((X - Y)ᴴ *ᵥ v)) ((X + Y)ᴴ *ᵥ v)
    rw [lkR_comm, lkR_smul, lkR_comm, lkN_smul, ← hform] at hp
    have h1 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ g / 2)
    have h2 := mul_le_mul_of_nonneg_left hw hg.le
    have h3 : g / 2 * (2 / g * lkR v ((X * M * Xᴴ - Y * M * Yᴴ) *ᵥ v)) =
        lkR v ((X * M * Xᴴ - Y * M * Yᴴ) *ᵥ v) := by
      field_simp
    have h4 : g / 2 * (((2 / g) ^ 2 * lkN ((X - Y)ᴴ *ᵥ v) + lkN ((X + Y)ᴴ *ᵥ v)) / 2) =
        g * (lkN ((X - Y)ᴴ *ᵥ v) / g ^ 2 + lkN ((X + Y)ᴴ *ᵥ v) / 4) := by
      ring
    rw [h3, h4] at h1
    exact h1.trans h2

/-- `√(2 - 2cⱼ)`, continued by `0`. -/
noncomputable def lkTw (c : Fin 3 → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (2 - 2 * (if h : j < 3 then c ⟨j, h⟩ else 1))

theorem lkTw_of_lt (c : Fin 3 → ℝ) (j : ℕ) (h : j < 3) :
    lkTw c j = Real.sqrt (2 - 2 * c ⟨j, h⟩) := by
  unfold lkTw
  rw [dif_pos h]

theorem lkTw_antitone (c : Fin 3 → ℝ) (hc : Monotone c) (hc1 : ∀ i, c i ≤ 1) :
    Antitone (lkTw c) := by
  intro i j hij
  unfold lkTw
  refine Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) 2)
  by_cases hj : j < 3
  · have hi : i < 3 := hij.trans_lt hj
    rw [dif_pos hj, dif_pos hi]
    exact hc (Fin.mk_le_mk.2 hij)
  · rw [dif_neg hj]
    by_cases hi : i < 3
    · rw [dif_pos hi]
      exact hc1 _
    · rw [dif_neg hi]

theorem lk_crude_all (X Y : LkM 6 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hXY : Xᴴ * Y = lkD c) (M : LkM 3 3) (hM : LkC M)
    (hD : (X * M * Xᴴ - Y * M * Yᴴ).IsHermitian) (j : ℕ) (hj : j < 6) :
    (j < 3 → (eigs _ hD).getD j 0 ≤ lkTw c j) ∧ (3 ≤ j → (eigs _ hD).getD j 0 ≤ 0) := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  constructor
  · intro h3
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h0 : 0 ≤ lkTw c j := Real.sqrt_nonneg _
    refine lk_crude_level X Y hX hY c hXY M hM hD j hj _ (by linarith) fun i hi => ?_
    have h1 : lkTw c j ^ 2 = 2 - 2 * c ⟨j, h3⟩ := by
      rw [lkTw_of_lt c j h3]
      exact Real.sq_sqrt (by linarith [hc1 ⟨j, h3⟩])
    have h2 : c ⟨j, h3⟩ ≤ c i := hc hi
    nlinarith [mul_nonneg h0 hε.le, sq_nonneg ε]
  · intro h3
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact lk_crude_level X Y hX hY c hXY M hM hD j hj ε hε fun i hi => absurd i.2 (by omega)

theorem lk_conj_herm {d : ℕ} (X : LkM d 3) (M : LkM 3 3) (hM : M.IsHermitian) :
    (X * M * Xᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose X hM

theorem lk_crude (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hXY : Xᴴ * Y = lkD c)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTw c j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  choose e he1 he2 using fun i : Fin 3 =>
    lk_sign ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0)
  obtain ⟨M, hM, h1⟩ := lk_signed _ _ hXA hYA e he1
  have hD : (X * M * Xᴴ - Y * M * Yᴴ).IsHermitian :=
    (lk_conj_herm X M hM.1).sub (lk_conj_herm Y M hM.1)
  have hnegD : -(X * M * Xᴴ - Y * M * Yᴴ) = X * (-M) * Xᴴ - Y * (-M) * Yᴴ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hD' : (X * (-M) * Xᴴ - Y * (-M) * Yᴴ).IsHermitian :=
    (lk_conj_herm X _ hM.1.neg).sub (lk_conj_herm Y _ hM.1.neg)
  have hup := lk_crude_all X Y hX hY c hc hXY M hM hD
  have hum := lk_crude_all X Y hX hY c hc hXY (-M) (lkC_neg M hM) hD'
  have hbot : ∀ j, j < 6 → (eigs _ hD).getD (6 - 1 - j) 0 = -(eigs _ hD').getD j 0 := by
    intro j hj
    have h2 := lk_eigs_neg _ hD hD.neg j hj
    rw [lk_eigs_congr hnegD hD.neg hD'] at h2
    linarith
  have htr : (X * M * Xᴴ - Y * M * Yᴴ).trace = 0 := by
    have h2 : ∀ Z : LkM 6 3, Zᴴ * Z = 1 → (Z * M * Zᴴ).trace = M.trace := by
      intro Z hZ
      rw [trace_mul_cycle, hZ, Matrix.one_mul]
    rw [trace_sub, h2 X hX, h2 Y hY, sub_self]
  have hT := lemmaT_proved A _ hA hD 3 (by norm_num) (lkTw c) (lkTw_antitone c hc hc1)
    (fun j => Real.sqrt_nonneg _) htr
    (fun j hj => (hup j (by omega)).1 hj)
    (fun j hj => by
      rw [hbot j (by omega)]
      exact neg_le_neg ((hum j (by omega)).1 hj))
    (fun j hj hj6 => (hup j hj6).2 hj)
    (fun j hj hj6 => by
      rw [hbot j hj6]
      exact neg_nonneg.2 ((hum j hj6).2 hj))
  have hmove : (A * (X * M * Xᴴ - Y * M * Yᴴ)).trace = (M * (Xᴴ * A * X - Yᴴ * A * Y)).trace := by
    rw [Matrix.mul_sub, trace_sub, lk_tr_move, lk_tr_move, ← trace_sub, ← Matrix.mul_sub]
  rw [hmove] at hT
  refine le_trans (le_of_eq ?_) (h1.trans hT)
  unfold total
  exact Finset.sum_congr rfl fun i _ => he2 i

theorem lk_bound_tau {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    bound A X Y hA hM = ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j :=
  Finset.sum_congr rfl fun j hj => by
    rw [lk_sines_tau X Y c hc hc0 hXY hM j (Finset.mem_range.1 hj)]

/-- The ratio is at most `r` whenever `r² (1 + c₀) ≥ 2`. -/
theorem lk_crude_ratio (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (r : ℝ) (hr : 0 ≤ r)
    (h : 2 ≤ r ^ 2 * (1 + c 0)) : total A X Y hXA hYA ≤ r * bound A X Y hA hM := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  refine (lk_crude A hA X Y hX hY c hc hXY hXA hYA).trans ?_
  rw [lk_bound_tau A hA X Y c hc hc0 hXY hM, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj3 := Finset.mem_range.1 hj
  have h1 : lkTw c j ≤ r * lkTau c j := by
    rw [lkTw_of_lt c j hj3, lkTau_of_lt c j hj3]
    have h2 : c 0 ≤ c ⟨j, hj3⟩ := hc (Fin.zero_le _)
    have h3 : 0 ≤ 1 - c ⟨j, hj3⟩ := by linarith [hc1 ⟨j, hj3⟩]
    have h4 : 0 ≤ r ^ 2 * (1 + c ⟨j, hj3⟩) - 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
    have h5 : 2 - 2 * c ⟨j, hj3⟩ ≤ r ^ 2 * (1 - c ⟨j, hj3⟩ ^ 2) := by
      nlinarith [mul_nonneg h3 h4]
    have h6 := Real.sqrt_le_sqrt h5
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at h6
    exact h6
  calc spread A hA (j + 1) * lkTw c j ≤ spread A hA (j + 1) * (r * lkTau c j) :=
        mul_le_mul_of_nonneg_left h1 (sp_spread_nonneg A hA _)
    _ = r * (spread A hA (j + 1) * lkTau c j) := by ring

/-! ## 15. Diagonal coordinates: `A` diagonal, `X`, `Y` principal -/

/-- The sines. -/
noncomputable def lkS (c : Fin 3 → ℝ) (i : Fin 3) : ℝ := Real.sqrt (1 - c i ^ 2)

/-- The weights `(σ₁, σ₂, σ₃, -σ₃, -σ₂, -σ₁)`. -/
def lkW (s : Fin 3 → ℝ) : Fin 6 → ℝ := ![s 0, s 1, s 2, -s 2, -s 1, -s 0]

/-- The weights `(1, 1, 1, 0, 0, 0)`. -/
def lkP6 : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]

/-- Admissible data. -/
def LkP (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) : Prop :=
  Antitone l ∧ Monotone c ∧ (∀ i, 0 ≤ c i) ∧ Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ Xᴴ * Y = lkD c

theorem lk_hh (l : Fin 6 → ℝ) (X : LkM 6 3) : (Xᴴ * lkD l * X).IsHermitian :=
  isHermitian_conjTranspose_mul_mul X (lkD_herm l)

/-- `F`. -/
noncomputable def lkF (l : Fin 6 → ℝ) (X Y : LkM 6 3) : ℝ :=
  ∑ i : Fin 3, |(eigs _ (lk_hh l X)).getD (i : ℕ) 0 - (eigs _ (lk_hh l Y)).getD (i : ℕ) 0|

/-- `R`. -/
noncomputable def lkB (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) : ℝ := ∑ i, l i * lkW (lkS c) i

theorem lkW_sum (s : Fin 3 → ℝ) (l : Fin 6 → ℝ) : ∑ i, l i * lkW s i =
    (l 0 - l 5) * s 0 + (l 1 - l 4) * s 1 + (l 2 - l 3) * s 2 := by
  have w0 : lkW s 0 = s 0 := rfl
  have w1 : lkW s 1 = s 1 := rfl
  have w2 : lkW s 2 = s 2 := rfl
  have w3 : lkW s 3 = -s 2 := rfl
  have w4 : lkW s 4 = -s 1 := rfl
  have w5 : lkW s 5 = -s 0 := rfl
  rw [Fin.sum_univ_six, w0, w1, w2, w3, w4, w5]
  ring

theorem lk_bound_w (A : LkM 6 6) (hA : A.IsHermitian) (mu : Fin 6 → ℝ)
    (he : ∀ i : Fin 6, (eigs A hA).getD (i : ℕ) 0 = mu i) (X Y : LkM 6 3) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    bound A X Y hA hM = ∑ i, mu i * lkW (lkS c) i := by
  have s1 : spread A hA (0 + 1) = mu 0 - mu 5 := by
    unfold spread
    rw [if_pos (by norm_num)]
    exact congrArg₂ (· - ·) (he 0) (he 5)
  have s2 : spread A hA (1 + 1) = mu 1 - mu 4 := by
    unfold spread
    rw [if_pos (by norm_num)]
    exact congrArg₂ (· - ·) (he 1) (he 4)
  have s3 : spread A hA (2 + 1) = mu 2 - mu 3 := by
    unfold spread
    rw [if_pos (by norm_num)]
    exact congrArg₂ (· - ·) (he 2) (he 3)
  have t0 : lkTau c 0 = lkS c 0 := lkTau_of_lt c 0 (by norm_num)
  have t1 : lkTau c 1 = lkS c 1 := lkTau_of_lt c 1 (by norm_num)
  have t2 : lkTau c 2 = lkS c 2 := lkTau_of_lt c 2 (by norm_num)
  rw [lk_bound_tau A hA X Y c hc hc0 hXY hM, lkW_sum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, s1, s2, s3, t0, t1, t2,
    zero_add]

theorem lk_diag_eig (l : Fin 6 → ℝ) (hl : Antitone l) (h : (lkD l).IsHermitian) (i : Fin 6) :
    (eigs (lkD l) h).getD (i : ℕ) 0 = l i :=
  lk_eigs_of_diag (lkD l) 1 h l hl (by rw [conjTranspose_one, Matrix.mul_one])
    (by rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]) i

theorem lk_bound_B (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) (hp : LkP l c X Y)
    (hA : (lkD l).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    bound (lkD l) X Y hA hM = lkB l c :=
  lk_bound_w (lkD l) hA l (lk_diag_eig l hp.1 hA) X Y c hp.2.1 hp.2.2.1 hp.2.2.2.2.2 hM

theorem lk_total_F (l : Fin 6 → ℝ) (X Y : LkM 6 3) (hX : (Xᴴ * lkD l * X).IsHermitian)
    (hY : (Yᴴ * lkD l * Y).IsHermitian) : total (lkD l) X Y hX hY = lkF l X Y := rfl

theorem lk_rot (U : LkM 6 6) (hU : U * Uᴴ = 1) (X Y : LkM 6 3) :
    (Uᴴ * X)ᴴ * (Uᴴ * Y) = Xᴴ * Y := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU,
    Matrix.one_mul]

theorem lk_rot_form (U D : LkM 6 6) (X : LkM 6 3) :
    (Uᴴ * X)ᴴ * D * (Uᴴ * X) = Xᴴ * (U * D * Uᴴ) * X := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- It is enough to bound diagonal data in principal bases. -/
theorem lk_from_diag (L : ℝ) (h : ∀ l c X Y, LkP l c X Y → lkF l X Y ≤ L * lkB l c) :
    TotalBound 6 L := by
  intro A X Y hA hX hY hM hXX hYY
  obtain ⟨U, l, hl, hle, -, hU2, hAe⟩ := sp_diag A hA
  obtain ⟨X', Y', c, hX', hY', hXY, hc, hc0, -, eX, eY, eS⟩ := lk_principal X Y hXX hYY
  have h1 := isHermitian_conjTranspose_mul_mul X' hA
  have h2 := isHermitian_conjTranspose_mul_mul Y' hA
  have h3 := isHermitian_conjTranspose_mul_self (X'ᴴ * Y')
  have hp : LkP l c (Uᴴ * X') (Uᴴ * Y') :=
    ⟨hl, hc, hc0, (lk_rot U hU2 X' X').trans hX', (lk_rot U hU2 Y' Y').trans hY',
      (lk_rot U hU2 X' Y').trans hXY⟩
  have hf : ∀ Z : LkM 6 3, (Uᴴ * Z)ᴴ * lkD l * (Uᴴ * Z) = Zᴴ * A * Z := by
    intro Z
    rw [lk_rot_form, ← hAe]
  have ht : total A X Y hX hY = lkF l (Uᴴ * X') (Uᴴ * Y') := by
    unfold total lkF
    rw [lk_eigs_congr (hf X') (lk_hh l _) h1, lk_eigs_congr (hf Y') (lk_hh l _) h2]
    exact Finset.sum_congr rfl fun i _ => by rw [eX A hA h1 hX i i.2, eY A hA h2 hY i i.2]
  have hb : bound A X Y hA hM = lkB l c := by
    have h4 := lk_bound_w A hA l hle X' Y' c hc hc0 hXY h3
    refine Eq.trans ?_ h4
    exact Finset.sum_congr rfl fun j hj => by rw [eS h3 hM j (Finset.mem_range.1 hj)]
  rw [ht, hb]
  exact h _ _ _ _ hp

theorem lkD_affine {n : ℕ} (r s : ℝ) (a : Fin n → ℝ) :
    lkD (fun i => r * a i + s) = (r : ℂ) • lkD a + (s : ℂ) • (1 : LkM n n) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, lkD_app, Matrix.one_apply_eq,
      smul_eq_mul]
    push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, lkD_ne _ h, Matrix.one_apply_ne h,
      smul_eq_mul, mul_zero, add_zero]

theorem lk_conj_affine {n p : ℕ} (V : LkM p n) (W : LkM n p) (D : LkM n n) (r s : ℂ) :
    V * (r • D + s • (1 : LkM n n)) * W = r • (V * D * W) + s • (V * W) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]

theorem lk_eig_affine (l : Fin 6 → ℝ) (r s : ℝ) (hr : 0 ≤ r) (X : LkM 6 3) (hX : Xᴴ * X = 1)
    (i : Fin 3) : (eigs _ (lk_hh (fun j => r * l j + s) X)).getD (i : ℕ) 0 =
      r * (eigs _ (lk_hh l X)).getD (i : ℕ) 0 + s := by
  obtain ⟨U, lam, h1, h2, h3, h4, h5⟩ := sp_diag _ (lk_hh l X)
  rw [h2 i]
  refine lk_eigs_of_diag _ U _ (fun j => r * lam j + s) ?_ h4 ?_ i
  · intro a b hab
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 hab) hr) le_rfl
  · have h5' : Xᴴ * lkD l * X = U * lkD lam * Uᴴ := h5
    rw [lkD_affine r s l, lkD_affine r s lam, lk_conj_affine, lk_conj_affine, hX, h4, h5']

theorem lkF_affine (l : Fin 6 → ℝ) (r s : ℝ) (hr : 0 ≤ r) (X Y : LkM 6 3) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) : lkF (fun j => r * l j + s) X Y = r * lkF l X Y := by
  unfold lkF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lk_eig_affine l r s hr X hX i, lk_eig_affine l r s hr Y hY i]
  have h : ∀ a b : ℝ, r * a + s - (r * b + s) = r * (a - b) := fun a b => by ring
  rw [h, abs_mul, abs_of_nonneg hr]

theorem lkB_affine (l : Fin 6 → ℝ) (r s : ℝ) (c : Fin 3 → ℝ) :
    lkB (fun j => r * l j + s) c = r * lkB l c := by
  unfold lkB
  rw [lkW_sum, lkW_sum]
  ring

theorem lkS_nonneg (c : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ lkS c i := Real.sqrt_nonneg _

theorem lkB_ge (l : Fin 6 → ℝ) (hl : Antitone l) (c : Fin 3 → ℝ) :
    (l 0 - l 5) * lkS c 0 ≤ lkB l c := by
  unfold lkB
  rw [lkW_sum]
  have h1 : l 4 ≤ l 1 := hl (by decide)
  have h2 : l 3 ≤ l 2 := hl (by decide)
  have h3 := mul_nonneg (sub_nonneg.2 h1) (lkS_nonneg c 1)
  have h4 := mul_nonneg (sub_nonneg.2 h2) (lkS_nonneg c 2)
  linarith

theorem lk_ratio_F (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) (hp : LkP l c X Y) (r : ℝ)
    (hr : 0 ≤ r) (h : 2 ≤ r ^ 2 * (1 + c 0)) : lkF l X Y ≤ r * lkB l c := by
  have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  have h1 := lk_crude_ratio (lkD l) (lkD_herm l) X Y hp.2.2.2.1 hp.2.2.2.2.1 c hp.2.1 hp.2.2.1
    hp.2.2.2.2.2 (lk_hh l X) (lk_hh l Y) hM r hr h
  rw [lk_total_F, lk_bound_B l c X Y hp] at h1
  exact h1

/-- It is enough to treat `l₀ = 1`, `l₅ = 0`. -/
theorem lk_normal (L : ℝ) (h : ∀ l c X Y, LkP l c X Y → l 0 = 1 → l 5 = 0 →
    lkF l X Y ≤ L * lkB l c) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) : lkF l X Y ≤ L * lkB l c := by
  have h05 : l 5 ≤ l 0 := hp.1 (by decide)
  rcases h05.eq_or_lt with h0 | h0
  · have h1 := lk_ratio_F l c X Y hp 2 zero_le_two (by nlinarith [hp.2.2.1 0])
    have e : ∀ i j : Fin 6, i ≤ j → l i - l j = 0 := by
      intro i j hij
      have a1 : l j ≤ l i := hp.1 hij
      have a2 : l i ≤ l 0 := hp.1 (Fin.zero_le i)
      have a3 : l 5 ≤ l j := hp.1 (Fin.le_last j)
      linarith
    have hB : lkB l c = 0 := by
      unfold lkB
      rw [lkW_sum, e 0 5 (by decide), e 1 4 (by decide), e 2 3 (by decide)]
      ring
    rw [hB, mul_zero] at h1 ⊢
    exact h1
  · have hd : 0 < l 0 - l 5 := sub_pos.2 h0
    have hi : 0 < (l 0 - l 5)⁻¹ := inv_pos.2 hd
    have hm : (l 0 - l 5)⁻¹ * (l 0 - l 5) = 1 := inv_mul_cancel₀ hd.ne'
    have hp' : LkP (fun j => (l 0 - l 5)⁻¹ * l j + -((l 0 - l 5)⁻¹ * l 5)) c X Y :=
      ⟨fun a b hab => add_le_add (mul_le_mul_of_nonneg_left (hp.1 hab) hi.le) le_rfl, hp.2⟩
    have h1 := h _ c X Y hp'
      (by
        show (l 0 - l 5)⁻¹ * l 0 + -((l 0 - l 5)⁻¹ * l 5) = 1
        linarith)
      (by
        show (l 0 - l 5)⁻¹ * l 5 + -((l 0 - l 5)⁻¹ * l 5) = 0
        ring)
    rw [lkF_affine l _ _ hi.le X Y hp.2.2.2.1 hp.2.2.2.2.1, lkB_affine] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    have h3 : ∀ x : ℝ, (l 0 - l 5) * ((l 0 - l 5)⁻¹ * x) = x := fun x => by
      rw [← mul_assoc, mul_comm (l 0 - l 5), hm, one_mul]
    have h4 : (l 0 - l 5) * (L * ((l 0 - l 5)⁻¹ * lkB l c)) = L * lkB l c := by
      rw [mul_left_comm, h3]
    rw [h3, h4] at h2
    exact h2

/-! ## 16. Compactness and the maximiser -/

theorem lk_closed_all {τ : Type*} [TopologicalSpace τ] {ι : Sort*} (P : ι → τ → Prop)
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  have e : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by
    ext x
    exact Set.mem_iInter.symm
  rw [e]
  exact isClosed_iInter h

theorem lk_closed_le {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f g : Fin n → Fin n → τ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) (hg : ∀ i j, Continuous (g i j)) :
    IsClosed {x | ∀ i j, i ≤ j → f i j x ≤ g i j x} := by
  refine lk_closed_all (fun i x => ∀ j, i ≤ j → f i j x ≤ g i j x) fun i => ?_
  refine lk_closed_all (fun j x => i ≤ j → f i j x ≤ g i j x) fun j => ?_
  exact lk_closed_all (fun (_ : i ≤ j) x => f i j x ≤ g i j x) fun _ =>
    isClosed_le (hf i j) (hg i j)

theorem lk_closed_and {τ : Type*} [TopologicalSpace τ] {P Q : τ → Prop} (h1 : IsClosed {x | P x})
    (h2 : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} := h1.inter h2

theorem lk_box_mat {ι κ : Type*} (ρ : ℝ) :
    IsCompact {M : Matrix ι κ ℂ | ∀ i j, ‖M i j‖ ≤ ρ} := by
  have h : IsCompact {M : ι → κ → ℂ | ∀ i j, ‖M i j‖ ≤ ρ} := by
    have e : {M : ι → κ → ℂ | ∀ i j, ‖M i j‖ ≤ ρ} =
        Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ => Metric.closedBall (0 : ℂ) ρ := by
      ext M
      constructor
      · intro h i _ j _
        exact mem_closedBall_zero_iff.2 (h i j)
      · intro h i j
        exact mem_closedBall_zero_iff.1 (h i (Set.mem_univ i) j (Set.mem_univ j))
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact h

theorem lk_box_vec {n : ℕ} : IsCompact {a : Fin n → ℝ | ∀ i, a i ∈ Set.Icc (0 : ℝ) 1} := by
  have e : {a : Fin n → ℝ | ∀ i, a i ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    ext a
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  rw [e]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem lk_iso_entry {d k : ℕ} (X : LkM d k) (hX : Xᴴ * X = 1) (i : Fin d) (j : Fin k) :
    ‖X i j‖ ≤ 1 := by
  have h1 : lkN (fun s => X s j) = 1 := by
    rw [lk_col, hX, Matrix.one_apply_eq, Complex.one_re]
  have h2 : lkN (fun s => X s j) = ∑ s, ‖X s j‖ ^ 2 := sp_norm_dot _
  have h3 : ‖X i j‖ ^ 2 ≤ ∑ s, ‖X s j‖ ^ 2 :=
    Finset.single_le_sum (f := fun s => ‖X s j‖ ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← h2, h1] at h3
  nlinarith [norm_nonneg (X i j)]

/-- The parameter space. -/
abbrev LkT := (Fin 6 → ℝ) × (Fin 3 → ℝ) × LkM 6 3 × LkM 6 3

/-- Normalised data on which the crude ratio bound does not yet give `r`. -/
def lkK (r : ℝ) : Set LkT :=
  {p | LkP p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.1 0 = 1 ∧ p.1 5 = 0 ∧ r ^ 2 * (1 + p.2.1 0) ≤ 2}

theorem lk_cl (i : Fin 6) : Continuous fun p : LkT => p.1 i :=
  (continuous_apply i).comp continuous_fst

theorem lk_cc (i : Fin 3) : Continuous fun p : LkT => p.2.1 i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

theorem lk_cX : Continuous fun p : LkT => p.2.2.1 :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)

theorem lk_cY : Continuous fun p : LkT => p.2.2.2 :=
  continuous_snd.comp (continuous_snd.comp continuous_snd)

theorem lk_cD {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → Fin n → ℝ)
    (hf : ∀ i, Continuous fun x => f x i) : Continuous fun x => lkD (f x) :=
  Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hf i))

theorem lkK_closed (r : ℝ) : IsClosed (lkK r) := by
  have h1 : IsClosed {p : LkT | Antitone p.1} := by
    have h := lk_closed_le (fun (_ : Fin 6) j (p : LkT) => p.1 j) (fun i _ p => p.1 i)
      (fun _ j => lk_cl j) fun i _ => lk_cl i
    have e : {p : LkT | Antitone p.1} = {p : LkT | ∀ i j, i ≤ j → p.1 j ≤ p.1 i} := by
      ext p
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [e]
    exact h
  have h2 : IsClosed {p : LkT | Monotone p.2.1} := by
    have h := lk_closed_le (fun (i : Fin 3) _ (p : LkT) => p.2.1 i) (fun _ j p => p.2.1 j)
      (fun i _ => lk_cc i) fun _ j => lk_cc j
    have e : {p : LkT | Monotone p.2.1} = {p : LkT | ∀ i j, i ≤ j → p.2.1 i ≤ p.2.1 j} := by
      ext p
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [e]
    exact h
  have h3 : IsClosed {p : LkT | ∀ i, 0 ≤ p.2.1 i} :=
    lk_closed_all (fun i (p : LkT) => 0 ≤ p.2.1 i) fun i =>
      isClosed_le continuous_const (lk_cc i)
  have h4 : IsClosed {p : LkT | p.2.2.1ᴴ * p.2.2.1 = 1} :=
    isClosed_eq (lk_cX.matrix_conjTranspose.matrix_mul lk_cX) continuous_const
  have h5 : IsClosed {p : LkT | p.2.2.2ᴴ * p.2.2.2 = 1} :=
    isClosed_eq (lk_cY.matrix_conjTranspose.matrix_mul lk_cY) continuous_const
  have h6 : IsClosed {p : LkT | p.2.2.1ᴴ * p.2.2.2 = lkD p.2.1} :=
    isClosed_eq (lk_cX.matrix_conjTranspose.matrix_mul lk_cY) (lk_cD _ lk_cc)
  have h7 : IsClosed {p : LkT | p.1 0 = 1} := isClosed_eq (lk_cl 0) continuous_const
  have h8 : IsClosed {p : LkT | p.1 5 = 0} := isClosed_eq (lk_cl 5) continuous_const
  have h9 : IsClosed {p : LkT | r ^ 2 * (1 + p.2.1 0) ≤ 2} :=
    isClosed_le (continuous_const.mul (continuous_const.add (lk_cc 0))) continuous_const
  exact lk_closed_and (lk_closed_and h1 (lk_closed_and h2 (lk_closed_and h3
    (lk_closed_and h4 (lk_closed_and h5 h6))))) (lk_closed_and h7 (lk_closed_and h8 h9))

theorem lkK_compact (r : ℝ) : IsCompact (lkK r) := by
  refine (lk_box_vec.prod (lk_box_vec.prod ((lk_box_mat 1).prod (lk_box_mat 1)))).of_isClosed_subset
    (lkK_closed r) ?_
  rintro ⟨l, c, X, Y⟩ ⟨hp, h0, h5, -⟩
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp
  have h0' : l 0 = 1 := h0
  have h5' : l 5 = 0 := h5
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ⟨hc0 i, lk_cos_le X Y c hX hY hXY i⟩,
    lk_iso_entry X hX, lk_iso_entry Y hY⟩
  · have h : l 5 ≤ l i := hl (Fin.le_last i)
    exact h5'.symm.le.trans h
  · have h : l i ≤ l 0 := hl (Fin.zero_le i)
    exact h.trans h0'.le

theorem lkF_cont : Continuous fun p : LkT => lkF p.1 p.2.2.1 p.2.2.2 := by
  have hD := lk_cD (fun p : LkT => p.1) lk_cl
  refine continuous_finsetSum _ fun i _ => Continuous.abs (Continuous.sub ?_ ?_)
  · exact lk_eigs_cont (fun p : LkT => p.2.2.1ᴴ * lkD p.1 * p.2.2.1)
      ((lk_cX.matrix_conjTranspose.matrix_mul hD).matrix_mul lk_cX) (fun p => lk_hh _ _) i i.2
  · exact lk_eigs_cont (fun p : LkT => p.2.2.2ᴴ * lkD p.1 * p.2.2.2)
      ((lk_cY.matrix_conjTranspose.matrix_mul hD).matrix_mul lk_cY) (fun p => lk_hh _ _) i i.2

theorem lkB_cont : Continuous fun p : LkT => lkB p.1 p.2.1 := by
  have hs : ∀ i, Continuous fun p : LkT => lkS p.2.1 i := fun i =>
    (continuous_const.sub ((lk_cc i).pow 2)).sqrt
  have e : (fun p : LkT => lkB p.1 p.2.1) = fun p : LkT => (p.1 0 - p.1 5) * lkS p.2.1 0 +
      (p.1 1 - p.1 4) * lkS p.2.1 1 + (p.1 2 - p.1 3) * lkS p.2.1 2 :=
    funext fun p => lkW_sum (lkS p.2.1) p.1
  rw [e]
  exact ((((lk_cl 0).sub (lk_cl 5)).mul (hs 0)).add (((lk_cl 1).sub (lk_cl 4)).mul (hs 1))).add
    (((lk_cl 2).sub (lk_cl 3)).mul (hs 2))

theorem lkK_pos (r : ℝ) (hr : 1 < r) (p : LkT) (hp : p ∈ lkK r) : 0 < lkB p.1 p.2.1 := by
  obtain ⟨hP, h0, h5, h⟩ := hp
  have hc0 : 0 ≤ p.2.1 0 := hP.2.2.1 0
  have h1 : p.2.1 0 < 1 := by
    by_contra hge
    have h2 : 1 ≤ p.2.1 0 := not_lt.1 hge
    have h3 : 1 < r ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 h2)]
  have h2 : 0 < lkS p.2.1 0 := Real.sqrt_pos.2 (by
    nlinarith [mul_pos (sub_pos.2 h1) (by linarith : (0 : ℝ) < 1 + p.2.1 0)])
  have h3 := lkB_ge p.1 hP.1 p.2.1
  rw [h0, h5, sub_zero, one_mul] at h3
  exact h2.trans_le h3

/-- A continuous ratio with positive denominator attains its maximum on a compact set. -/
theorem lk_attain_gen {T : Type*} [TopologicalSpace T] (K : Set T) (hK : IsCompact K) (F B : T → ℝ)
    (hF : Continuous F) (hB : Continuous B) (hpos : ∀ p ∈ K, 0 < B p) (p₀ : T) (h₀ : p₀ ∈ K) :
    ∃ q ∈ K, ∀ p ∈ K, F p / B p ≤ F q / B q := by
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨p₀, h₀⟩
    (hF.continuousOn.div hB.continuousOn fun p hp => (hpos p hp).ne')
  exact ⟨q, hq, fun p hp => isMaxOn_iff.1 hmax p hp⟩

/-- The ratio attains its maximum on the compact set. -/
theorem lk_attain (r : ℝ) (hr : 1 < r) (p₀ : LkT) (h₀ : p₀ ∈ lkK r) :
    ∃ q ∈ lkK r, ∀ p ∈ lkK r, lkF p.1 p.2.2.1 p.2.2.2 / lkB p.1 p.2.1 ≤
      lkF q.1 q.2.2.1 q.2.2.2 / lkB q.1 q.2.1 := by
  exact lk_attain_gen (lkK r) (lkK_compact r) _ _ lkF_cont lkB_cont (lkK_pos r hr) p₀ h₀

/-- **The maximiser.** -/
theorem lk_max (hno : ¬ TotalBound 6 1) : ∃ (L : ℝ) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ)
    (X Y : LkM 6 3), 1 < L ∧ LkP l c X Y ∧ 0 < lkB l c ∧ lkF l X Y = L * lkB l c ∧
      TotalBound 6 L := by
  obtain ⟨l, c, X, Y, hp, h0, h5, hlt⟩ : ∃ l c X Y, LkP l c X Y ∧ l 0 = 1 ∧ l 5 = 0 ∧
      lkB l c < lkF l X Y := by
    by_contra h
    refine hno (lk_from_diag 1 (lk_normal 1 fun l c X Y hp h0 h5 => ?_))
    by_contra h2
    refine h ⟨l, c, X, Y, hp, h0, h5, ?_⟩
    have h3 := not_le.1 h2
    rwa [one_mul] at h3
  have hc0 := hp.2.2.1 0
  have hB0 : 0 ≤ lkB l c := by
    have h1 := lkB_ge l hp.1 c
    rw [h0, h5, sub_zero, one_mul] at h1
    exact (lkS_nonneg c 0).trans h1
  have h2B := lk_ratio_F l c X Y hp 2 zero_le_two (by nlinarith)
  have hB : 0 < lkB l c := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = lkF l X Y / lkB l c := ⟨_, rfl⟩
  have hrB : lkF l X Y = r * lkB l c := by rw [hr, div_mul_cancel₀ _ hB.ne']
  have hr1 : 1 < r := by rw [hr, one_lt_div hB]; exact hlt
  have hmem : ((l, c, X, Y) : LkT) ∈ lkK r := by
    refine ⟨hp, h0, h5, ?_⟩
    show r ^ 2 * (1 + c 0) ≤ 2
    by_contra hgt
    have hgt' := not_le.1 hgt
    have h1c : 0 < 1 + c 0 := by linarith
    have hq : 0 ≤ 2 / (1 + c 0) := by positivity
    have h1 : Real.sqrt (2 / (1 + c 0)) ^ 2 * (1 + c 0) = 2 := by
      rw [Real.sq_sqrt hq, div_mul_cancel₀ _ h1c.ne']
    have h2 := lk_ratio_F l c X Y hp _ (Real.sqrt_nonneg _) h1.ge
    rw [hrB] at h2
    have h3 : r ≤ Real.sqrt (2 / (1 + c 0)) := le_of_mul_le_mul_right h2 hB
    have h4 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ r) h3 2
    have h5 := mul_le_mul_of_nonneg_right h4 h1c.le
    linarith
  obtain ⟨q, hq, hmax⟩ := lk_attain r hr1 (l, c, X, Y) hmem
  have hqB := lkK_pos r hr1 q hq
  obtain ⟨L, hL⟩ : ∃ L, L = lkF q.1 q.2.2.1 q.2.2.2 / lkB q.1 q.2.1 := ⟨_, rfl⟩
  have hmax' : ∀ p ∈ lkK r, lkF p.1 p.2.2.1 p.2.2.2 / lkB p.1 p.2.1 ≤ L := by
    intro p hp'
    rw [hL]
    exact hmax p hp'
  have hrL : r ≤ L := by
    have h1 : lkF l X Y / lkB l c ≤ L := hmax' (l, c, X, Y) hmem
    rw [hr]
    exact h1
  refine ⟨L, q.1, q.2.1, q.2.2.1, q.2.2.2, hr1.trans_le hrL, hq.1, hqB, ?_, ?_⟩
  · rw [hL, div_mul_cancel₀ _ hqB.ne']
  · refine lk_from_diag L (lk_normal L fun l' c' X' Y' hp' h0' h5' => ?_)
    by_cases hc : r ^ 2 * (1 + c' 0) ≤ 2
    · have h1 : ((l', c', X', Y') : LkT) ∈ lkK r := ⟨hp', h0', h5', hc⟩
      have h2 : lkF l' X' Y' / lkB l' c' ≤ L := hmax' (l', c', X', Y') h1
      have h3 : 0 < lkB l' c' := lkK_pos r hr1 (l', c', X', Y') h1
      exact (div_le_iff₀ h3).1 h2
    · have h1 := lk_ratio_F l' c' X' Y' hp' r (by linarith) (not_le.1 hc).le
      have h2 : 0 ≤ lkB l' c' := by
        have h3 := lkB_ge l' hp'.1 c'
        rw [h0', h5', sub_zero, one_mul] at h3
        exact (lkS_nonneg c' 0).trans h3
      exact h1.trans (mul_le_mul_of_nonneg_right hrL h2)

/-! ## 17. First order variation of `A` at the maximiser -/

theorem lkS_antitone (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) {i j : Fin 3}
    (hij : i ≤ j) : lkS c j ≤ lkS c i :=
  Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (hc0 i) (hc hij) 2) 1)

theorem lkW_antitone (s : Fin 3 → ℝ) (h01 : s 1 ≤ s 0) (h12 : s 2 ≤ s 1) (h2 : 0 ≤ s 2) :
    Antitone (lkW s) := by
  have h3 : -s 2 ≤ s 2 := by linarith
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i
  · exact h01
  · exact h12
  · exact h3
  · exact neg_le_neg h12
  · exact neg_le_neg h01

theorem lkP6_antitone : Antitone lkP6 := by
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i
  · exact le_refl (1 : ℝ)
  · exact le_refl (1 : ℝ)
  · exact zero_le_one' ℝ
  · exact le_refl (0 : ℝ)
  · exact le_refl (0 : ℝ)

theorem lk_tr_D {n : ℕ} (a : Fin n → ℝ) : (lkD a).trace.re = ∑ i, a i := by
  rw [trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

theorem lk_tr_diag {n : ℕ} (U : LkM n n) (hU : Uᴴ * U = 1) (a b : Fin n → ℝ) :
    ((U * lkD a * Uᴴ) * (U * lkD b * Uᴴ)).trace.re = ∑ i, a i * b i := by
  have h : (U * lkD a * Uᴴ) * (U * lkD b * Uᴴ) = U * (lkD a * lkD b) * Uᴴ := by
    calc (U * lkD a * Uᴴ) * (U * lkD b * Uᴴ) = U * lkD a * (Uᴴ * U) * lkD b * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (lkD a * lkD b) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U]
  rw [h, trace_mul_cycle, hU, Matrix.one_mul, lkD_mul, lk_tr_D]

/-- von Neumann's inequality against a diagonal matrix. -/
theorem lk_vn_left {n : ℕ} (U : LkM n n) (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) (a b : Fin n → ℝ)
    (ha : Antitone a) (hb : Antitone b) :
    (lkD a * (U * lkD b * Uᴴ)).trace.re ≤ ∑ i, a i * b i :=
  sp_trace_le (lkD a) (U * lkD b * Uᴴ) 1 U a b ha hb (by rw [conjTranspose_one, Matrix.mul_one])
    (by rw [conjTranspose_one, Matrix.mul_one]) h1 h2
    (by rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]) rfl

theorem lk_vn_right {n : ℕ} (U : LkM n n) (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) (a b : Fin n → ℝ)
    (ha : Antitone a) (hb : Antitone b) :
    ((U * lkD a * Uᴴ) * lkD b).trace.re ≤ ∑ i, a i * b i :=
  sp_trace_le (U * lkD a * Uᴴ) (lkD b) U 1 a b ha hb h1 h2
    (by rw [conjTranspose_one, Matrix.mul_one]) (by rw [conjTranspose_one, Matrix.mul_one]) rfl
    (by rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul])

theorem lk_pert (A E : LkM 6 6) (X : LkM 6 3) (t : ℝ) (M : LkM 3 3) :
    (M * (Xᴴ * A * X - Xᴴ * (A + (t : ℂ) • E) * X)).trace.re =
      -(t * (E * (X * M * Xᴴ)).trace.re) := by
  have h : Xᴴ * A * X - Xᴴ * (A + (t : ℂ) • E) * X = -((t : ℂ) • (Xᴴ * E * X)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [h, Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul, smul_eq_mul, Complex.neg_re,
    Complex.re_ofReal_mul, lk_tr_move]

theorem lk_tr_pert (A E Q : LkM 6 6) (t : ℝ) : ((A + (t : ℂ) • E) * Q).trace.re =
    (A * Q).trace.re + t * (E * Q).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]

/-- The stationarity defect. -/
noncomputable def lkPsi (L : ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) (M N : LkM 3 3) (U : LkM 6 6) :
    LkM 6 6 := X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • (U * lkD (lkW (lkS c)) * Uᴴ)

/-- **Step `t > 0`.** Uses maximality at `A + tE`. -/
theorem lk_dir_pos (L : ℝ) (hL : 0 ≤ L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hatt : lkF l X Y = L * lkB l c) (hT : TotalBound 6 L) (E : LkM 6 6)
    (hE : E.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ∃ (M N : LkM 3 3) (U : LkM 6 6), LkC M ∧ LkC N ∧ U * Uᴴ = 1 ∧
      (E * lkPsi L c X Y M N U).trace.re ≤ 0 ∧
      0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re +
        t * (E * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re := by
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp
  have hA' : (lkD l + (t : ℂ) • E).IsHermitian := (lkD_herm l).add (lk_smul_herm t E hE)
  have hXA := isHermitian_conjTranspose_mul_mul X hA'
  have hYA := isHermitian_conjTranspose_mul_mul Y hA'
  have hM0 := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  choose e he1 he2 using fun i : Fin 3 =>
    lk_sign ((eigs _ (lk_hh l X)).getD (i : ℕ) 0 - (eigs _ (lk_hh l Y)).getD (i : ℕ) 0)
  obtain ⟨M, hM, m1⟩ := lk_signed _ _ (lk_hh l X) hXA e he1
  obtain ⟨N, hN, n1⟩ := lk_signed _ _ (lk_hh l Y) hYA (fun i => -e i) (fun i => by
    rcases he1 i with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg]))
  rw [lk_pert] at m1 n1
  have hF : lkF l X Y ≤ -(t * (E * (X * M * Xᴴ)).trace.re) + -(t * (E * (Y * N * Yᴴ)).trace.re) +
      total (lkD l + (t : ℂ) • E) X Y hXA hYA := by
    refine le_trans ?_ (add_le_add (add_le_add m1 n1) le_rfl)
    unfold lkF total
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    try beta_reduce
    rw [he2 i]
    have h1 : e i * ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) ≤
        |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| := by
      rcases he1 i with h | h
      · rw [h, one_mul]
        exact le_abs_self _
      · rw [h, neg_one_mul]
        exact neg_le_abs _
    linarith
  obtain ⟨U, mu, hmu, hmue, hU1, hU2, hAe⟩ := sp_diag _ hA'
  have hAe' : lkD l + (t : ℂ) • E = U * lkD mu * Uᴴ := hAe
  have hs01 := lkS_antitone c hc hc0 (by decide : (0 : Fin 3) ≤ 1)
  have hs12 := lkS_antitone c hc hc0 (by decide : (1 : Fin 3) ≤ 2)
  have hW := lkW_antitone (lkS c) hs01 hs12 (lkS_nonneg c 2)
  have a2 := hT _ X Y hA' hXA hYA hM0 hX hY
  have a3 : bound (lkD l + (t : ℂ) • E) X Y hA' hM0 =
      (lkD l * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re +
        t * (E * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re := by
    rw [lk_bound_w _ hA' mu hmue X Y c hc hc0 hXY hM0, ← lk_tr_diag U hU1 mu (lkW (lkS c)),
      ← hAe', lk_tr_pert]
  have a4 : (lkD l * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re ≤ lkB l c :=
    lk_vn_left U hU1 hU2 l _ hl hW
  refine ⟨M, N, U, hM, hN, hU2, ?_, ?_⟩
  · have a5 : (E * lkPsi L c X Y M N U).trace.re = (E * (X * M * Xᴴ)).trace.re +
        (E * (Y * N * Yᴴ)).trace.re - L * (E * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re := by
      unfold lkPsi
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, trace_sub, trace_add, trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
    rw [a5]
    rw [a3] at a2
    have a6 := mul_le_mul_of_nonneg_left a4 hL
    rw [hatt] at hF
    by_contra hneg
    have a7 := mul_pos ht (not_le.1 hneg)
    nlinarith
  · have b1 := lk_vn_right U hU1 hU2 mu lkP6 hmu lkP6_antitone
    rw [← lk_tr_diag U hU1 mu lkP6, ← hAe', lk_tr_pert, lk_tr_pert] at b1
    rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re]
    linarith

/-! ### The limit `t → 0` -/

theorem lkR_cont {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) (z : Fin n → ℂ) : Continuous fun x => lkR z (f x *ᵥ z) := by
  have h1 : Continuous fun x => f x *ᵥ z := hf.matrix_mulVec continuous_const
  have h2 : Continuous fun x => star z ⬝ᵥ (f x *ᵥ z) := Continuous.dotProduct continuous_const h1
  exact Complex.continuous_re.comp h2

theorem lk_conj_cont {τ : Type*} [TopologicalSpace τ] (Z : LkM 6 3) (f : τ → LkM 3 3)
    (hf : Continuous f) : Continuous fun x => Z * f x * Zᴴ := by
  have h1 : Continuous fun x => Z * f x := continuous_const.matrix_mul hf
  exact h1.matrix_mul continuous_const

theorem lkC_closed {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) : IsClosed {x | LkC (f x)} := by
  have h1 : IsClosed {x | (f x)ᴴ = f x} := isClosed_eq hf.matrix_conjTranspose hf
  have h2 : IsClosed {x | ∀ z, |lkR z (f x *ᵥ z)| ≤ lkN z} := by
    exact lk_closed_all (fun z x => |lkR z (f x *ᵥ z)| ≤ lkN z) fun z =>
      isClosed_le (lkR_cont f hf z).abs continuous_const
  exact h1.inter h2

theorem lk_trace_cont {τ : Type*} [TopologicalSpace τ] (E : LkM 6 6) (f : τ → LkM 6 6)
    (hf : Continuous f) : Continuous fun x => (E * f x).trace.re := by
  have h1 : Continuous fun x => E * f x := continuous_const.matrix_mul hf
  exact Complex.continuous_re.comp h1.matrix_trace

theorem lk_unit_entry {n : ℕ} (U : LkM n n) (hU : U * Uᴴ = 1) (i j : Fin n) : ‖U i j‖ ≤ 1 :=
  lk_iso_entry U (mul_eq_one_comm.1 hU) i j

/-- **Step `t = 0`.** -/
theorem lk_dir_zero (L : ℝ) (hL : 0 ≤ L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hatt : lkF l X Y = L * lkB l c) (hT : TotalBound 6 L) (E : LkM 6 6)
    (hE : E.IsHermitian) :
    ∃ (M N : LkM 3 3) (U : LkM 6 6), LkC M ∧ LkC N ∧ U * Uᴴ = 1 ∧
      (E * lkPsi L c X Y M N U).trace.re ≤ 0 ∧
      0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6), Z = {p |
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ LkC p.2.1 ∧ LkC p.2.2.1 ∧ p.2.2.2 * p.2.2.2ᴴ = 1 ∧
      (E * lkPsi L c X Y p.2.1 p.2.2.1 p.2.2.2).trace.re ≤ 0 ∧
      0 ≤ (lkD l * (p.2.2.2 * lkD lkP6 * p.2.2.2ᴴ - lkD lkP6)).trace.re +
        p.1 * (E * (p.2.2.2 * lkD lkP6 * p.2.2.2ᴴ - lkD lkP6)).trace.re} := ⟨_, rfl⟩
  have c1 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.1 := continuous_fst
  have c2 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.2.1 :=
    continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have cU : ∀ D : LkM 6 6, Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 =>
      p.2.2.2 * D * p.2.2.2ᴴ := fun D =>
    (c4.matrix_mul continuous_const).matrix_mul c4.matrix_conjTranspose
  have cPsi : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 =>
      lkPsi L c X Y p.2.1 p.2.2.1 p.2.2.2 :=
    ((lk_conj_cont X _ c2).add (lk_conj_cont Y _ c3)).sub
      ((cU (lkD (lkW (lkS c)))).const_smul (L : ℂ))
  have cPi : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 =>
      p.2.2.2 * lkD lkP6 * p.2.2.2ᴴ - lkD lkP6 := (cU (lkD lkP6)).sub continuous_const
  have hclosed : IsClosed Z := by
    rw [hZ]
    exact lk_closed_and (isClosed_Icc.preimage c1) (lk_closed_and (lkC_closed _ c2)
      (lk_closed_and (lkC_closed _ c3) (lk_closed_and
        (isClosed_eq (c4.matrix_mul c4.matrix_conjTranspose) continuous_const)
        (lk_closed_and (isClosed_le (lk_trace_cont E _ cPsi) continuous_const)
          (isClosed_le continuous_const ((lk_trace_cont (lkD l) _ cPi).add
            (c1.mul (lk_trace_cont E _ cPi))))))))
  have hcomp : IsCompact Z := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((lk_box_mat 2).prod
      ((lk_box_mat 2).prod (lk_box_mat 1)))).of_isClosed_subset hclosed ?_
    rw [hZ]
    rintro ⟨t, M, N, U⟩ ⟨h1, h2, h3, h4, -, -⟩
    exact ⟨h1, lkC_entry M h2, lkC_entry N h3, lk_unit_entry U h4⟩
  have hTc : IsClosed (Prod.fst '' Z) := (hcomp.image continuous_fst).isClosed
  have hmem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Prod.fst '' Z := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    obtain ⟨M, N, U, h1, h2, h3, h4, h5⟩ :=
      lk_dir_pos L hL l c X Y hp hatt hT E hE _ (one_div_pos.2 hn)
    refine ⟨(1 / ((n : ℝ) + 1), M, N, U), ?_, rfl⟩
    rw [hZ]
    exact ⟨⟨(one_div_pos.2 hn).le, hn1⟩, h1, h2, h3, h4, h5⟩
  have h0 : (0 : ℝ) ∈ Prod.fst '' Z :=
    hTc.mem_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Eventually.of_forall hmem)
  obtain ⟨⟨t, M, N, U⟩, hq, ht⟩ := h0
  have ht' : t = 0 := ht
  subst ht'
  rw [hZ] at hq
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hq
  refine ⟨M, N, U, h1, h2, h3, h4, ?_⟩
  have h6 : 0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re +
      0 * (E * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re := h5
  rw [zero_mul, add_zero] at h6
  exact h6

/-! ## 18. A gap `λ₃ > λ₄` splits the limit frame into blocks -/

theorem lk_gap_real (l a : Fin 6 → ℝ) (hl : Antitone l) (hgap : l 3 < l 2) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) (hs : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = 3)
    (h : l 0 + l 1 + l 2 ≤
      l 0 * a 0 + l 1 * a 1 + l 2 * a 2 + l 3 * a 3 + l 4 * a 4 + l 5 * a 5) :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (l 2 + l 3) / 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (l 2 - l 3) / 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  have l01 : l 1 ≤ l 0 := hl (by decide)
  have l12 : l 2 ≤ l 1 := hl (by decide)
  have l34 : l 4 ≤ l 3 := hl (by decide)
  have l45 : l 5 ≤ l 4 := hl (by decide)
  have q0 := mul_nonneg (by linarith : 0 ≤ l 0 - m - k) (sub_nonneg.2 (h1 0))
  have q1 := mul_nonneg (by linarith : 0 ≤ l 1 - m - k) (sub_nonneg.2 (h1 1))
  have q2 := mul_nonneg (by linarith : 0 ≤ l 2 - m - k) (sub_nonneg.2 (h1 2))
  have q3 := mul_nonneg (by linarith : 0 ≤ m - k - l 3) (h0 3)
  have q4 := mul_nonneg (by linarith : 0 ≤ m - k - l 4) (h0 4)
  have q5 := mul_nonneg (by linarith : 0 ≤ m - k - l 5) (h0 5)
  have hs' := congrArg (fun x => m * x) hs
  have hs2 : m * (a 0 + a 1 + a 2 + a 3 + a 4 + a 5) = m * 3 := hs'
  have hkk : k * ((1 - a 0) + (1 - a 1) + (1 - a 2) + a 3 + a 4 + a 5) ≤ 0 := by
    clear hm hk hs'
    nlinarith [q0, q1, q2, q3, q4, q5, hs2, h]
  have hz : (1 - a 0) + (1 - a 1) + (1 - a 2) + a 3 + a 4 + a 5 ≤ 0 := by
    by_contra hne
    have := mul_pos hk0 (not_le.1 hne)
    linarith
  have b0 := h1 0
  have b1 := h1 1
  have b2 := h1 2
  have b3 := h0 3
  have b4 := h0 4
  have b5 := h0 5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem lk_sq_zero (x y z : ℂ) (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have k : ∀ w : ℂ, ‖w‖ ^ 2 ≤ 0 → w = 0 := fun w hw =>
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hw (sq_nonneg _)))
  have hx := sq_nonneg ‖x‖
  have hy := sq_nonneg ‖y‖
  have hz := sq_nonneg ‖z‖
  exact ⟨k x (by linarith), k y (by linarith), k z (by linarith)⟩

theorem lk_block (l : Fin 6 → ℝ) (hl : Antitone l) (hgap : l 3 < l 2) (U : LkM 6 6)
    (hU : U * Uᴴ = 1) (h : 0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re) :
    (∀ i j : Fin 6, (i : ℕ) < 3 → 3 ≤ (j : ℕ) → U i j = 0) ∧
      ∀ i j : Fin 6, 3 ≤ (i : ℕ) → (j : ℕ) < 3 → U i j = 0 := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  obtain ⟨a, ha⟩ : ∃ a : Fin 6 → ℝ, ∀ i, a i = ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 :=
    ⟨_, fun i => rfl⟩
  have hrow : ∀ i, a i + (‖U i 3‖ ^ 2 + ‖U i 4‖ ^ 2 + ‖U i 5‖ ^ 2) = 1 := by
    intro i
    have h1 := sp_row_sum U hU i
    rw [Fin.sum_univ_six] at h1
    rw [ha i]
    linarith
  have hcol : ∀ j, ‖U 0 j‖ ^ 2 + ‖U 1 j‖ ^ 2 + ‖U 2 j‖ ^ 2 + ‖U 3 j‖ ^ 2 + ‖U 4 j‖ ^ 2 +
      ‖U 5 j‖ ^ 2 = 1 := by
    intro j
    have h1 := sp_row_sum Uᴴ (by rw [conjTranspose_conjTranspose]; exact hU') j
    have h2 : ∀ i, ‖Uᴴ j i‖ = ‖U i j‖ := fun i => by rw [conjTranspose_apply, norm_star]
    rw [Fin.sum_univ_six, h2, h2, h2, h2, h2, h2] at h1
    exact h1
  have t1 : (lkD l * (U * lkD lkP6 * Uᴴ)).trace.re = ∑ i, l i * a i := by
    have h1 : lkD l * (U * lkD lkP6 * Uᴴ) = lkD l * U * lkD lkP6 * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1]
    refine (sp_trace_entries U l lkP6).trans (Finset.sum_congr rfl fun i _ => ?_)
    have p0 : lkP6 0 = 1 := rfl
    have p1 : lkP6 1 = 1 := rfl
    have p2 : lkP6 2 = 1 := rfl
    have p3 : lkP6 3 = 0 := rfl
    have p4 : lkP6 4 = 0 := rfl
    have p5 : lkP6 5 = 0 := rfl
    rw [Fin.sum_univ_six, p0, p1, p2, p3, p4, p5, ha i]
    ring
  have t2 : (lkD l * lkD lkP6).trace.re = l 0 + l 1 + l 2 := by
    have p0 : lkP6 0 = 1 := rfl
    have p1 : lkP6 1 = 1 := rfl
    have p2 : lkP6 2 = 1 := rfl
    have p3 : lkP6 3 = 0 := rfl
    have p4 : lkP6 4 = 0 := rfl
    have p5 : lkP6 5 = 0 := rfl
    rw [lkD_mul, lk_tr_D, Fin.sum_univ_six, p0, p1, p2, p3, p4, p5]
    ring
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, t1, t2, Fin.sum_univ_six] at h
  have hs : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = 3 := by
    rw [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5]
    linarith [hcol 0, hcol 1, hcol 2]
  have hn : ∀ x y z : ℂ, 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := fun x y z => by positivity
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := lk_gap_real l a hl hgap
    (fun i => by rw [ha i]; exact hn _ _ _)
    (fun i => by linarith [hrow i, hn (U i 3) (U i 4) (U i 5)]) hs (by linarith)
  have hi : ∀ i : Fin 6, (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 ∨
      (i : ℕ) = 5 := fun i => by
    have := i.2
    omega
  have hup : ∀ i : Fin 6, (i : ℕ) < 3 → a i = 1 := by
    intro i h3
    rcases hi i with h4 | h4 | h4 | h4 | h4 | h4
    · obtain rfl : i = 0 := Fin.ext h4
      exact e0
    · obtain rfl : i = 1 := Fin.ext h4
      exact e1
    · obtain rfl : i = 2 := Fin.ext h4
      exact e2
    all_goals exact absurd h3 (by omega)
  have hlo : ∀ i : Fin 6, 3 ≤ (i : ℕ) → a i = 0 := by
    intro i h3
    rcases hi i with h4 | h4 | h4 | h4 | h4 | h4
    · exact absurd h3 (by omega)
    · exact absurd h3 (by omega)
    · exact absurd h3 (by omega)
    · obtain rfl : i = 3 := Fin.ext h4
      exact e3
    · obtain rfl : i = 4 := Fin.ext h4
      exact e4
    · obtain rfl : i = 5 := Fin.ext h4
      exact e5
  constructor
  · intro i j h3 h4
    have h5 := hrow i
    rw [hup i h3] at h5
    obtain ⟨z3, z4, z5⟩ := lk_sq_zero (U i 3) (U i 4) (U i 5) (by linarith)
    rcases hi j with h6 | h6 | h6 | h6 | h6 | h6
    · exact absurd h4 (by omega)
    · exact absurd h4 (by omega)
    · exact absurd h4 (by omega)
    · obtain rfl : j = 3 := Fin.ext h6
      exact z3
    · obtain rfl : j = 4 := Fin.ext h6
      exact z4
    · obtain rfl : j = 5 := Fin.ext h6
      exact z5
  · intro i j h3 h4
    have h5 := ha i
    rw [hlo i h3] at h5
    obtain ⟨z0, z1, z2⟩ := lk_sq_zero (U i 0) (U i 1) (U i 2) h5.symm
    rcases hi j with h6 | h6 | h6 | h6 | h6 | h6
    · obtain rfl : j = 0 := Fin.ext h6
      exact z0
    · obtain rfl : j = 1 := Fin.ext h6
      exact z1
    · obtain rfl : j = 2 := Fin.ext h6
      exact z2
    all_goals exact absurd h4 (by omega)

/-! ### Block diagonal 6 x 6 matrices -/

/-- `Fin 6` as two blocks. -/
def lkE : Fin 6 ≃ Fin 3 ⊕ Fin 3 := (finSumFinEquiv (m := 3) (n := 3)).symm

theorem lkE_inl (a : Fin 3) : ((lkE.symm (Sum.inl a) : Fin 6) : ℕ) = a := rfl

theorem lkE_inr (a : Fin 3) : ((lkE.symm (Sum.inr a) : Fin 6) : ℕ) = 3 + a := rfl

/-- `G₁ ⊕ G₂`. -/
def lkUp (G₁ G₂ : LkM 3 3) : LkM 6 6 := (fromBlocks G₁ 0 0 G₂).submatrix lkE lkE

theorem lkUp_mul (A B C D : LkM 3 3) : lkUp A B * lkUp C D = lkUp (A * C) (B * D) := by
  unfold lkUp
  have h : (fromBlocks A 0 0 B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromBlocks C 0 0 D : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) =
      fromBlocks (A * C) 0 0 (B * D) := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [submatrix_mul_equiv, h]

theorem lkUp_star (A B : LkM 3 3) : (lkUp A B)ᴴ = lkUp Aᴴ Bᴴ := by
  unfold lkUp
  rw [conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero]

theorem lkUp_one : lkUp 1 1 = 1 := by
  unfold lkUp
  rw [fromBlocks_one, submatrix_one_equiv]

theorem lkUp_inj {A B C D : LkM 3 3} (h : lkUp A B = lkUp C D) : A = C ∧ B = D := by
  have e : ∀ (G₁ G₂ : LkM 3 3) (a b : Fin 3 ⊕ Fin 3),
      lkUp G₁ G₂ (lkE.symm a) (lkE.symm b) = fromBlocks G₁ 0 0 G₂ a b := by
    intro G₁ G₂ a b
    show fromBlocks G₁ 0 0 G₂ (lkE (lkE.symm a)) (lkE (lkE.symm b)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · ext i j
    have h1 := e A B (Sum.inl i) (Sum.inl j)
    rw [h, e] at h1
    exact h1.symm
  · ext i j
    have h1 := e A B (Sum.inr i) (Sum.inr j)
    rw [h, e] at h1
    exact h1.symm

theorem lkUp_of (U : LkM 6 6) (h1 : ∀ i j : Fin 6, (i : ℕ) < 3 → 3 ≤ (j : ℕ) → U i j = 0)
    (h2 : ∀ i j : Fin 6, 3 ≤ (i : ℕ) → (j : ℕ) < 3 → U i j = 0) :
    ∃ V₁ V₂ : LkM 3 3, U = lkUp V₁ V₂ := by
  refine ⟨Matrix.of fun a b => U (lkE.symm (Sum.inl a)) (lkE.symm (Sum.inl b)),
    Matrix.of fun a b => U (lkE.symm (Sum.inr a)) (lkE.symm (Sum.inr b)), ?_⟩
  ext i j
  obtain ⟨a, rfl⟩ := lkE.symm.surjective i
  obtain ⟨b, rfl⟩ := lkE.symm.surjective j
  unfold lkUp
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases a with a | a
  · rcases b with b | b
    · rfl
    · exact h1 _ _ (by rw [lkE_inl]; exact a.2) (by rw [lkE_inr]; omega)
  · rcases b with b | b
    · exact h2 _ _ (by rw [lkE_inr]; omega) (by rw [lkE_inl]; exact b.2)
    · rfl

theorem lkUp_W (s : Fin 3 → ℝ) :
    lkD (lkW s) = lkUp (lkD s) (lkD fun i => -s (Fin.rev i)) := by
  unfold lkUp
  rw [fromBlocks_diagonal, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Constraints on the two spectral blocks. -/
def LkG (lo hi tr : ℝ) (G : LkM 3 3) : Prop :=
  G.IsHermitian ∧ (∀ z, lo * lkN z ≤ lkR z (G *ᵥ z)) ∧ (∀ z, lkR z (G *ᵥ z) ≤ hi * lkN z) ∧
    G.trace = (tr : ℂ)

theorem lkG_of (lo hi tr : ℝ) (V : LkM 3 3) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (a : Fin 3 → ℝ)
    (hlo : ∀ i, lo ≤ a i) (hhi : ∀ i, a i ≤ hi) (htr : ∑ i, a i = tr) :
    LkG lo hi tr (V * lkD a * Vᴴ) := by
  have hf : ∀ z, lkR z ((V * lkD a * Vᴴ) *ᵥ z) = lkR (Vᴴ *ᵥ z) (lkD a *ᵥ (Vᴴ *ᵥ z)) := by
    intro z
    rw [← mulVec_mulVec, ← mulVec_mulVec, lkR_mulVec]
  have hn : ∀ z, lkN (Vᴴ *ᵥ z) = lkN z := fun z =>
    lk_iso Vᴴ (by rw [conjTranspose_conjTranspose]; exact h2) z
  refine ⟨isHermitian_mul_mul_conjTranspose V (lkD_herm a), fun z => ?_, fun z => ?_, ?_⟩
  · rw [hf, ← hn z]
    exact lk_diag_ge a _ lo hlo
  · rw [hf, ← hn z]
    exact lk_diag_le a _ hi fun i => Or.inr (hhi i)
  · rw [trace_mul_cycle, h1, Matrix.one_mul, trace_diagonal, ← htr, Complex.ofReal_sum]

theorem lkG_C (lo hi tr : ℝ) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (G : LkM 3 3) (hG : LkG lo hi tr G) :
    LkC G := by
  refine ⟨hG.1, fun z => ?_⟩
  have hn := lkN_nonneg z
  have a1 := hG.2.1 z
  have a2 := hG.2.2.1 z
  have a3 := mul_nonneg h0 hn
  have a4 := mul_le_mul_of_nonneg_right h1 hn
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## 19. Separation: the point of least norm -/

theorem lk_fro {n : ℕ} (z : LkM n n) (hz : z.IsHermitian) :
    (z * z).trace.re = ∑ j, lkN fun s => z s j := by
  have h : z * z = zᴴ * z := by rw [hz.eq]
  rw [h, Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (lk_col z j).symm

/-- The one-variable inequality behind the least norm argument. -/
theorem lk_min_real (f g b : ℝ) (hf : 0 < f) (hg : 0 ≤ g) (hb : b ≤ 0)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f ≤ f + 2 * t * (b - f) + t ^ 2 * g) : False := by
  have hs : 0 < f + g := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = f / (f + g) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos hf hs
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hs]; linarith
  have hts : t * (f + g) = f := by rw [ht, div_mul_cancel₀ _ hs.ne']
  have hm := h t ht0.le ht1
  have p1 : t * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hb
  have p2 : 0 < t * f := mul_pos ht0 hf
  have p3 : t * (t * (f + g)) = t * f := by rw [hts]
  have p4 : 0 ≤ t ^ 2 * f := mul_nonneg (sq_nonneg t) hf.le
  linarith

/-- A compact convex set of Hermitian matrices that meets every half space `tr (E z) ≤ 0`
contains `0`. -/
theorem lk_sep {n : ℕ} (S : Set (LkM n n)) (hS : IsCompact S) (hne : S.Nonempty)
    (hH : ∀ z ∈ S, z.IsHermitian)
    (hconv : ∀ z ∈ S, ∀ w ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → z + (t : ℂ) • (w - z) ∈ S)
    (hdir : ∀ E : LkM n n, E.IsHermitian → ∃ z ∈ S, (E * z).trace.re ≤ 0) :
    (0 : LkM n n) ∈ S := by
  have hcont : Continuous fun z : LkM n n => (z * z).trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_mul continuous_id).matrix_trace
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  obtain ⟨w, hw, hzw⟩ := hdir z (hH z hz)
  have f0 : 0 ≤ (z * z).trace.re := by
    rw [lk_fro z (hH z hz)]
    exact Finset.sum_nonneg fun j _ => lkN_nonneg _
  have g0 : 0 ≤ ((w - z) * (w - z)).trace.re := by
    rw [lk_fro (w - z) ((hH w hw).sub (hH z hz))]
    exact Finset.sum_nonneg fun j _ => lkN_nonneg _
  have hexp : ∀ t : ℝ, ((z + (t : ℂ) • (w - z)) * (z + (t : ℂ) • (w - z))).trace.re =
      (z * z).trace.re + 2 * t * ((z * w).trace.re - (z * z).trace.re) +
        t ^ 2 * ((w - z) * (w - z)).trace.re := by
    intro t
    have hc : ((w - z) * z).trace = (z * (w - z)).trace := trace_mul_comm _ _
    have he : (z * (w - z)).trace.re = (z * w).trace.re - (z * z).trace.re := by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [hc, he]
    ring
  have f1 : (z * z).trace.re = 0 := by
    by_contra hne0
    refine lk_min_real _ _ _ (lt_of_le_of_ne f0 (Ne.symm hne0)) g0 hzw fun t ht0 ht1 => ?_
    rw [← hexp t]
    exact isMinOn_iff.1 hmin _ (hconv z hz w hw t ht0 ht1)
  have hcol : ∀ j, (fun s => z s j) = 0 := by
    intro j
    have h1 := Finset.single_le_sum (f := fun j => lkN fun s => z s j)
      (fun j _ => lkN_nonneg _) (Finset.mem_univ j)
    have h2 : lkN (fun s => z s j) ≤ ∑ j, lkN fun s => z s j := h1
    rw [← lk_fro z (hH z hz), f1] at h2
    exact lkN_eq_zero _ h2
  have hz0 : z = 0 := by
    ext s j
    exact congrFun (hcol j) s
  rw [← hz0]
  exact hz

theorem lk_form_conv (M M' : LkM 3 3) (t : ℝ) (z : Fin 3 → ℂ) :
    lkR z ((M + (t : ℂ) • (M' - M)) *ᵥ z) =
      lkR z (M *ᵥ z) + t * (lkR z (M' *ᵥ z) - lkR z (M *ᵥ z)) := by
  rw [add_mulVec, smul_mulVec, sub_mulVec, lkR_add, lkR_smul, lkR_sub]

theorem lk_mid (a b lo hi t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (a1 : lo ≤ a) (a2 : a ≤ hi)
    (b1 : lo ≤ b) (b2 : b ≤ hi) : lo ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ hi := by
  have h2 : 0 ≤ 1 - t := sub_nonneg.2 h1
  constructor
  · nlinarith [mul_nonneg h2 (sub_nonneg.2 a1), mul_nonneg h0 (sub_nonneg.2 b1)]
  · nlinarith [mul_nonneg h2 (sub_nonneg.2 a2), mul_nonneg h0 (sub_nonneg.2 b2)]

theorem lkC_conv (M M' : LkM 3 3) (h : LkC M) (h' : LkC M') (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    LkC (M + (t : ℂ) • (M' - M)) := by
  refine ⟨h.1.add (lk_smul_herm t _ (h'.1.sub h.1)), fun z => ?_⟩
  rw [lk_form_conv]
  have a := abs_le.1 (h.2 z)
  have b := abs_le.1 (h'.2 z)
  exact abs_le.2 (lk_mid _ _ _ _ t h0 h1 a.1 a.2 b.1 b.2)

theorem lkG_conv (lo hi tr : ℝ) (M M' : LkM 3 3) (h : LkG lo hi tr M) (h' : LkG lo hi tr M')
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : LkG lo hi tr (M + (t : ℂ) • (M' - M)) := by
  refine ⟨h.1.add (lk_smul_herm t _ (h'.1.sub h.1)), fun z => ?_, fun z => ?_, ?_⟩
  · rw [lk_form_conv]
    exact (lk_mid _ _ _ _ t h0 h1 (h.2.1 z) (h.2.2.1 z) (h'.2.1 z) (h'.2.2.1 z)).1
  · rw [lk_form_conv]
    exact (lk_mid _ _ _ _ t h0 h1 (h.2.1 z) (h.2.2.1 z) (h'.2.1 z) (h'.2.2.1 z)).2
  · rw [trace_add, trace_smul, trace_sub, h.2.2.2, h'.2.2.2, sub_self, smul_zero, add_zero]

/-! ## 20. The determinant step -/

theorem lk_spec (M : LkM 3 3) (hM : M.IsHermitian) : ∃ lam : Fin 3 → ℝ,
    (∀ i, ∃ z, lkN z = 1 ∧ lkR z (M *ᵥ z) = lam i) ∧ M.det = ((∏ i, lam i : ℝ) : ℂ) ∧
      M.trace.re = ∑ i, lam i := by
  obtain ⟨U, lam, -, -, h3, h4, h5⟩ := sp_diag M hM
  have h5' : M = U * lkD lam * Uᴴ := h5
  refine ⟨lam, fun i => ⟨fun s => U s i, ?_, ?_⟩, ?_, ?_⟩
  · rw [lk_col, h3, Matrix.one_apply_eq, Complex.one_re]
  · have h6 : M * U = U * lkD lam := by
      rw [h5', Matrix.mul_assoc, h3, Matrix.mul_one]
    have h7 : M *ᵥ (fun s => U s i) = (lam i : ℂ) • fun s => U s i := by
      funext s
      have h8 : (M * U) s i = U s i * (lam i : ℂ) := by
        rw [h6]
        exact mul_diagonal _ _ _ _
      show (M * U) s i = (lam i : ℂ) * U s i
      rw [h8, mul_comm]
    have h9 : lkR (fun s => U s i) (fun s => U s i) = 1 := by
      have h10 := lk_col U i
      rw [h3, Matrix.one_apply_eq, Complex.one_re] at h10
      exact h10
    rw [h7, lkR_smul, h9, mul_one]
  · rw [h5', det_mul, det_mul, mul_right_comm, ← det_mul, h4, det_one, one_mul, det_diagonal,
      Complex.ofReal_prod]
  · rw [h5', trace_mul_cycle, h3, Matrix.one_mul, lk_tr_D]

theorem lk_det_C (M : LkM 3 3) (hM : LkC M) : ‖M.det‖ ≤ 1 := by
  obtain ⟨lam, h1, h2, -⟩ := lk_spec M hM.1
  have h3 : ∀ i, |lam i| ≤ 1 := by
    intro i
    obtain ⟨z, hz, hz2⟩ := h1 i
    have h4 := hM.2 z
    rw [hz2, hz] at h4
    exact h4
  rw [h2, Complex.norm_real, Real.norm_eq_abs, Fin.prod_univ_three, abs_mul, abs_mul]
  have h4 : |lam 0| * |lam 1| ≤ 1 := by
    nlinarith [h3 0, h3 1, abs_nonneg (lam 0), abs_nonneg (lam 1)]
  nlinarith [h3 2, abs_nonneg (lam 2), mul_nonneg (abs_nonneg (lam 0)) (abs_nonneg (lam 1))]

theorem lk_det_G (s : Fin 3 → ℝ) (h2 : 0 ≤ s 2) (h12 : s 2 ≤ s 1) (h01 : s 1 ≤ s 0)
    (G : LkM 3 3) (hG : LkG (s 2) (s 0) (s 0 + s 1 + s 2) G) :
    s 0 * s 1 * s 2 ≤ ‖G.det‖ := by
  obtain ⟨lam, h3, h4, h5⟩ := lk_spec G hG.1
  have h6 : ∀ i, s 2 ≤ lam i ∧ lam i ≤ s 0 := by
    intro i
    obtain ⟨z, hz, hz2⟩ := h3 i
    have a1 := hG.2.1 z
    have a2 := hG.2.2.1 z
    rw [hz2, hz, mul_one] at a1 a2
    exact ⟨a1, a2⟩
  rw [hG.2.2.2, Complex.ofReal_re, Fin.sum_univ_three] at h5
  have h7 := prod_three_ge (s 0) (s 1) (s 2) (lam 0) (lam 1) (lam 2) h2 h12 h01 (h6 0).1 (h6 0).2
    (h6 1).1 (h6 1).2 (h6 2).1 (h6 2).2 h5.symm
  rw [h4, Complex.norm_real, Real.norm_eq_abs, Fin.prod_univ_three]
  exact h7.trans (le_abs_self _)

theorem lk_det_up (A B : LkM 3 3) : (lkUp A B).det = A.det * B.det := by
  unfold lkUp
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

/-- `[X Y]` as a square matrix. -/
def lkJoin (X Y : LkM 6 3) : LkM 6 6 := (fromCols X Y).submatrix id lkE

theorem lk_join_mul (X Y : LkM 6 3) (M N : LkM 3 3) :
    lkJoin X Y * lkUp M N * (lkJoin X Y)ᴴ = X * M * Xᴴ + Y * N * Yᴴ := by
  unfold lkJoin lkUp
  have h : (fromCols X Y : Matrix (Fin 6) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromBlocks M 0 0 N : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromRows Xᴴ Yᴴ : Matrix (Fin 3 ⊕ Fin 3) (Fin 6) ℂ) = X * M * Xᴴ + Y * N * Yᴴ := by
    simp only [fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, zero_add]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, h, submatrix_id_id]

theorem lk_join_det (X Y : LkM 6 3) (c : Fin 3 → ℝ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) :
    ((lkJoin X Y)ᴴ * lkJoin X Y).det = ((∏ i, (1 - c i * c i) : ℝ) : ℂ) := by
  have h1 : (lkJoin X Y)ᴴ * lkJoin X Y =
      (fromBlocks 1 (lkD c) (lkD c) 1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ).submatrix
        lkE lkE := by
    unfold lkJoin
    have h : (fromRows Xᴴ Yᴴ : Matrix (Fin 3 ⊕ Fin 3) (Fin 6) ℂ) *
        (fromCols X Y : Matrix (Fin 6) (Fin 3 ⊕ Fin 3) ℂ) = fromBlocks 1 (lkD c) (lkD c) 1 := by
      rw [fromRows_mul_fromCols, hX, hY, hXY, lk_cos_symm X Y c hXY]
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, h]
  have h2 : (1 : LkM 3 3) - lkD c * lkD c = lkD fun i => 1 - c i * c i := by
    rw [lkD_mul]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, lkD_app]
      push_cast
      ring
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, lkD_ne _ hij]
      ring
  rw [h1, det_submatrix_equiv_self, det_fromBlocks_one₁₁, h2, det_diagonal, Complex.ofReal_prod]

theorem lk_det_contra (L : ℝ) (hL : 1 < L) (c : Fin 3 → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hs2 : 0 < lkS c 2) (X Y : LkM 6 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (hXY : Xᴴ * Y = lkD c) (M N G₁ G₂ : LkM 3 3)
    (hM : LkC M) (hN : LkC N)
    (h1 : LkG (lkS c 2) (lkS c 0) (lkS c 0 + lkS c 1 + lkS c 2) G₁)
    (h2 : LkG (lkS c 2) (lkS c 0) (lkS c 0 + lkS c 1 + lkS c 2) G₂)
    (h0 : X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • lkUp G₁ (-G₂) = 0) : False := by
  have hs01 := lkS_antitone c hc hc0 (by decide : (0 : Fin 3) ≤ 1)
  have hs12 := lkS_antitone c hc hc0 (by decide : (1 : Fin 3) ≤ 2)
  have g1 := lk_det_G (lkS c) hs2.le hs12 hs01 G₁ h1
  have g2 := lk_det_G (lkS c) hs2.le hs12 hs01 G₂ h2
  have hP : 0 < lkS c 0 * lkS c 1 * lkS c 2 :=
    mul_pos (mul_pos (hs2.trans_le (hs12.trans hs01)) (hs2.trans_le hs12)) hs2
  have hsq : ∀ i, lkS c i ^ 2 = 1 - c i * c i := by
    intro i
    have h3 : 0 ≤ 1 - c i ^ 2 := by nlinarith [hc0 i, hc1 i]
    have h4 : lkS c i ^ 2 = 1 - c i ^ 2 := Real.sq_sqrt h3
    rw [h4]
    ring
  have hprod : ∏ i, (1 - c i * c i) = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by
    rw [Fin.prod_univ_three, ← hsq 0, ← hsq 1, ← hsq 2]
    ring
  have hD := sub_eq_zero.1 h0
  rw [← lk_join_mul] at hD
  have hdet := congrArg (fun Z : LkM 6 6 => ‖Z.det‖) hD
  have hdet' : ‖(lkJoin X Y * lkUp M N * (lkJoin X Y)ᴴ).det‖ =
      ‖((L : ℂ) • lkUp G₁ (-G₂)).det‖ := hdet
  have hJ : ‖(lkJoin X Y)ᴴ.det‖ * ‖(lkJoin X Y).det‖ = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by
    rw [← norm_mul, ← det_mul, lk_join_det X Y c hX hY hXY, hprod, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hR : ‖((L : ℂ) • lkUp G₁ (-G₂)).det‖ = L ^ 6 * (‖G₁.det‖ * ‖G₂.det‖) := by
    rw [det_smul, Fintype.card_fin, lk_det_up, det_neg, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hL)]
  rw [hR, det_mul, det_mul, lk_det_up, norm_mul, norm_mul, norm_mul] at hdet'
  have m1 := lk_det_C M hM
  have m2 := lk_det_C N hN
  have hMN : ‖M.det‖ * ‖N.det‖ ≤ 1 := by
    nlinarith [norm_nonneg M.det, norm_nonneg N.det]
  have hMN0 : 0 ≤ ‖M.det‖ * ‖N.det‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hleft : ‖(lkJoin X Y).det‖ * (‖M.det‖ * ‖N.det‖) * ‖(lkJoin X Y)ᴴ.det‖ ≤
      (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by
    calc ‖(lkJoin X Y).det‖ * (‖M.det‖ * ‖N.det‖) * ‖(lkJoin X Y)ᴴ.det‖ =
          (‖(lkJoin X Y)ᴴ.det‖ * ‖(lkJoin X Y).det‖) * (‖M.det‖ * ‖N.det‖) := by ring
      _ = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 * (‖M.det‖ * ‖N.det‖) := by rw [hJ]
      _ ≤ (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hMN (sq_nonneg _)
      _ = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := mul_one _
  have hright : (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 ≤ ‖G₁.det‖ * ‖G₂.det‖ := by
    rw [sq]
    exact mul_le_mul g1 g2 hP.le (hP.le.trans g1)
  have hL6 : 1 < L ^ 6 := one_lt_pow₀ hL (by norm_num)
  have hP2 : 0 < (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by positivity
  have h3 : L ^ 6 * (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 ≤ L ^ 6 * (‖G₁.det‖ * ‖G₂.det‖) :=
    mul_le_mul_of_nonneg_left hright (by linarith)
  have h4 := mul_lt_mul_of_pos_right hL6 hP2
  rw [one_mul] at h4
  linarith

/-! ## 21. At a maximiser with `σ₃ > 0` there is no gap -/

/-- The parameter set of the separation step. -/
abbrev LkV := LkM 3 3 × LkM 3 3 × LkM 3 3 × LkM 3 3

def lkZ (s : Fin 3 → ℝ) : Set LkV :=
  {p | LkC p.1 ∧ LkC p.2.1 ∧ LkG (s 2) (s 0) (s 0 + s 1 + s 2) p.2.2.1 ∧
    LkG (s 2) (s 0) (s 0 + s 1 + s 2) p.2.2.2}

noncomputable def lkPhi (L : ℝ) (X Y : LkM 6 3) (p : LkV) : LkM 6 6 :=
  X * p.1 * Xᴴ + Y * p.2.1 * Yᴴ - (L : ℂ) • lkUp p.2.2.1 (-p.2.2.2)

theorem lkUp_cont {τ : Type*} [TopologicalSpace τ] (f g : τ → LkM 3 3) (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => lkUp (f x) (g x) :=
  (Continuous.matrix_fromBlocks hf continuous_const continuous_const hg).matrix_submatrix lkE lkE

theorem lkG_closed {τ : Type*} [TopologicalSpace τ] (lo hi tr : ℝ) (f : τ → LkM 3 3)
    (hf : Continuous f) : IsClosed {x | LkG lo hi tr (f x)} := by
  have hz := lkR_cont f hf
  have h1 : IsClosed {x | (f x)ᴴ = f x} := isClosed_eq hf.matrix_conjTranspose hf
  have h2 : IsClosed {x | ∀ z, lo * lkN z ≤ lkR z (f x *ᵥ z)} :=
    lk_closed_all (fun z x => lo * lkN z ≤ lkR z (f x *ᵥ z)) fun z =>
      isClosed_le continuous_const (hz z)
  have h3 : IsClosed {x | ∀ z, lkR z (f x *ᵥ z) ≤ hi * lkN z} :=
    lk_closed_all (fun z x => lkR z (f x *ᵥ z) ≤ hi * lkN z) fun z =>
      isClosed_le (hz z) continuous_const
  have h4 : IsClosed {x | (f x).trace = (tr : ℂ)} := isClosed_eq hf.matrix_trace continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem lkZ_compact (s : Fin 3 → ℝ) (h2 : 0 ≤ s 2) (h0 : s 0 ≤ 1) : IsCompact (lkZ s) := by
  have c1 : Continuous fun p : LkV => p.1 := continuous_fst
  have c2 : Continuous fun p : LkV => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : LkV => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : LkV => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hcl : IsClosed (lkZ s) := lk_closed_and (lkC_closed _ c1) (lk_closed_and (lkC_closed _ c2)
    (lk_closed_and (lkG_closed _ _ _ _ c3) (lkG_closed _ _ _ _ c4)))
  refine ((lk_box_mat 2).prod ((lk_box_mat 2).prod ((lk_box_mat 2).prod
    (lk_box_mat 2)))).of_isClosed_subset hcl ?_
  rintro ⟨M, N, G₁, G₂⟩ ⟨hM, hN, h3, h4⟩
  exact ⟨lkC_entry M hM, lkC_entry N hN, lkC_entry G₁ (lkG_C _ _ _ h2 h0 G₁ h3),
    lkC_entry G₂ (lkG_C _ _ _ h2 h0 G₂ h4)⟩

theorem lkPhi_cont (L : ℝ) (X Y : LkM 6 3) : Continuous (lkPhi L X Y) := by
  have c1 : Continuous fun p : LkV => p.1 := continuous_fst
  have c2 : Continuous fun p : LkV => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : LkV => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : LkV => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact ((lk_conj_cont X _ c1).add (lk_conj_cont Y _ c2)).sub
    ((lkUp_cont _ _ c3 c4.neg).const_smul (L : ℂ))

theorem lkUp_herm (A B : LkM 3 3) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (lkUp A B).IsHermitian := by
  show (lkUp A B)ᴴ = lkUp A B
  rw [lkUp_star, hA.eq, hB.eq]

theorem lkPhi_herm (L : ℝ) (X Y : LkM 6 3) (p : LkV) (h1 : p.1.IsHermitian)
    (h2 : p.2.1.IsHermitian) (h3 : p.2.2.1.IsHermitian) (h4 : p.2.2.2.IsHermitian) :
    (lkPhi L X Y p).IsHermitian :=
  ((lk_conj_herm X _ h1).add (lk_conj_herm Y _ h2)).sub
    (lk_smul_herm L _ (lkUp_herm _ _ h3 h4.neg))

theorem lkUp_line (A B C D : LkM 3 3) (t : ℂ) :
    lkUp (A + t • (C - A)) (-(B + t • (D - B))) =
      lkUp A (-B) + t • (lkUp C (-D) - lkUp A (-B)) := by
  ext i j
  unfold lkUp
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, submatrix_apply]
  rcases lkE i with a | a
  · rcases lkE j with b | b
    · simp only [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
    · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, sub_self, smul_zero, add_zero]
  · rcases lkE j with b | b
    · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, sub_self, smul_zero, add_zero]
    · simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.neg_apply, smul_eq_mul]
      ring

theorem lkPhi_line (L : ℝ) (X Y : LkM 6 3) (M N G₁ G₂ M' N' G₁' G₂' : LkM 3 3) (t : ℂ) :
    lkPhi L X Y (M + t • (M' - M), N + t • (N' - N), G₁ + t • (G₁' - G₁), G₂ + t • (G₂' - G₂)) =
      lkPhi L X Y (M, N, G₁, G₂) +
        t • (lkPhi L X Y (M', N', G₁', G₂') - lkPhi L X Y (M, N, G₁, G₂)) := by
  have h1 : ∀ (Z : LkM 6 3) (a b : LkM 3 3), Z * (a + t • (b - a)) * Zᴴ =
      Z * a * Zᴴ + t • (Z * b * Zᴴ - Z * a * Zᴴ) := by
    intro Z a b
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul]
  show X * (M + t • (M' - M)) * Xᴴ + Y * (N + t • (N' - N)) * Yᴴ -
      (L : ℂ) • lkUp (G₁ + t • (G₁' - G₁)) (-(G₂ + t • (G₂' - G₂))) =
    X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • lkUp G₁ (-G₂) +
      t • (X * M' * Xᴴ + Y * N' * Yᴴ - (L : ℂ) • lkUp G₁' (-G₂') -
        (X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • lkUp G₁ (-G₂)))
  rw [h1, h1, lkUp_line]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lk_no_gap (L : ℝ) (hL : 1 < L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hatt : lkF l X Y = L * lkB l c) (hT : TotalBound 6 L)
    (hs2 : 0 < lkS c 2) (hgap : l 3 < l 2) : False := by
  have hp' := hp
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp'
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hs01 := lkS_antitone c hc hc0 (by decide : (0 : Fin 3) ≤ 1)
  have hs12 := lkS_antitone c hc hc0 (by decide : (1 : Fin 3) ≤ 2)
  have hs0 : lkS c 0 ≤ 1 := by
    have h1 : lkS c 0 ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg (c 0)])
    rwa [Real.sqrt_one] at h1
  have hlohi : ∀ i, lkS c 2 ≤ lkS c i ∧ lkS c i ≤ lkS c 0 := fun i =>
    ⟨lkS_antitone c hc hc0 (Fin.le_last i), lkS_antitone c hc hc0 (Fin.zero_le i)⟩
  have hdir : ∀ E : LkM 6 6, E.IsHermitian →
      ∃ z ∈ lkPhi L X Y '' lkZ (lkS c), (E * z).trace.re ≤ 0 := by
    intro E hE
    obtain ⟨M, N, U, hM, hN, hU, h1, h2⟩ :=
      lk_dir_zero L (by linarith) l c X Y hp hatt hT E hE
    obtain ⟨z1, z2⟩ := lk_block l hl hgap U hU h2
    obtain ⟨V₁, V₂, hV⟩ := lkUp_of U z1 z2
    have hVV : lkUp (V₁ * V₁ᴴ) (V₂ * V₂ᴴ) = lkUp 1 1 := by
      rw [← lkUp_mul, ← lkUp_star, ← hV, hU, lkUp_one]
    obtain ⟨v1, v2⟩ := lkUp_inj hVV
    have hQ : U * lkD (lkW (lkS c)) * Uᴴ = lkUp (V₁ * lkD (lkS c) * V₁ᴴ)
        (-(V₂ * lkD (fun i => lkS c (Fin.rev i)) * V₂ᴴ)) := by
      rw [lkUp_W, hV, lkUp_star, lkUp_mul, lkUp_mul, lkD_neg, Matrix.mul_neg, Matrix.neg_mul]
    refine ⟨_, ⟨(M, N, V₁ * lkD (lkS c) * V₁ᴴ, V₂ * lkD (fun i => lkS c (Fin.rev i)) * V₂ᴴ),
      ⟨hM, hN, ?_, ?_⟩, rfl⟩, ?_⟩
    · exact lkG_of _ _ _ V₁ (mul_eq_one_comm.1 v1) v1 _ (fun i => (hlohi i).1)
        (fun i => (hlohi i).2) (Fin.sum_univ_three _)
    · refine lkG_of _ _ _ V₂ (mul_eq_one_comm.1 v2) v2 _ (fun i => (hlohi _).1)
        (fun i => (hlohi _).2) ?_
      have h3 : ∑ i : Fin 3, lkS c (Fin.rev i) = lkS c 2 + lkS c 1 + lkS c 0 :=
        Fin.sum_univ_three _
      rw [h3]
      ring
    · have h4 : lkPhi L X Y (M, N, V₁ * lkD (lkS c) * V₁ᴴ,
          V₂ * lkD (fun i => lkS c (Fin.rev i)) * V₂ᴴ) = lkPsi L c X Y M N U := by
        unfold lkPsi
        rw [hQ]
        rfl
      rw [h4]
      exact h1
  have h0 : (0 : LkM 6 6) ∈ lkPhi L X Y '' lkZ (lkS c) := by
    refine lk_sep _ ((lkZ_compact (lkS c) hs2.le hs0).image (lkPhi_cont L X Y)) ?_ ?_ ?_ hdir
    · obtain ⟨z, hz, -⟩ := hdir 0 isHermitian_zero
      exact ⟨z, hz⟩
    · rintro z ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact lkPhi_herm L X Y p h1.1 h2.1 h3.1 h4.1
    · rintro z ⟨⟨M, N, G₁, G₂⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ w ⟨⟨M', N', G₁', G₂'⟩, ⟨k1, k2, k3, k4⟩, rfl⟩
        t ht0 ht1
      exact ⟨_, ⟨lkC_conv M M' h1 k1 t ht0 ht1, lkC_conv N N' h2 k2 t ht0 ht1,
        lkG_conv _ _ _ G₁ G₁' h3 k3 t ht0 ht1, lkG_conv _ _ _ G₂ G₂' h4 k4 t ht0 ht1⟩,
        lkPhi_line L X Y M N G₁ G₂ M' N' G₁' G₂' (t : ℂ)⟩
  obtain ⟨⟨M, N, G₁, G₂⟩, ⟨h1, h2, h3, h4⟩, h5⟩ := h0
  exact lk_det_contra L hL c hc hc0 hc1 hs2 X Y hX hY hXY M N G₁ G₂ h1 h2 h3 h4 h5

/-! ## 22. LINK 2 -/

theorem lk_build (A : LkM 6 6) (X Y : LkM 6 3) (c : Fin 3 → ℝ) (L : ℝ) (hA : A.IsHermitian)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc : Monotone c) (hL : 1 < L)
    (hs : spread A hA 3 = 0) (hb : 0 < bound A X Y hA hM)
    (hatt : total A X Y hXA hYA = L * bound A X Y hA hM) (hT : TotalBound 6 L) :
    Nonempty Extremiser :=
  ⟨{ A := A
     X := X
     Y := Y
     c := c
     L := L
     hA := hA
     hX := hXA
     hY := hYA
     hM := hM
     hXX := hX
     hYY := hY
     principal := hXY
     c_nonneg := hc0
     c_mono := hc
     c_le_one := lk_cos_le X Y c hX hY hXY
     one_lt_L := hL
     spread_three := hs
     bound_pos := hb
     attained := hatt
     maximal := hT }⟩

/-- If `σ₃ = 0` the two frames share a vector and span at most 5 dimensions. -/
theorem lk_five (X Y : LkM 6 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hXY : Xᴴ * Y = lkD c) (h2 : c 2 = 1) :
    ∃ Q : LkM 6 5, Qᴴ * Q = 1 ∧ Q * (Qᴴ * X) = X ∧ Q * (Qᴴ * Y) = Y := by
  have hcol : ∀ s, Y s 2 = X s 2 := by
    have h1 : lkN (fun s => (X - Y) s 2) ≤ 0 := by
      have h5 : ((X - Y)ᴴ * (X - Y)) 2 2 = ((2 - 2 * c 2 : ℝ) : ℂ) := by
        rw [lk_diff_gram X Y c hX hY hXY]
        exact lkD_app _ 2
      rw [lk_col, h5, Complex.ofReal_re, h2]
      norm_num
    have h3 := lkN_eq_zero _ h1
    intro s
    have h4 : X s 2 - Y s 2 = 0 := congrFun h3 s
    exact (sub_eq_zero.1 h4).symm
  obtain ⟨Q, hQ, hQX, hQY⟩ := lk_compress_two (n := 5) X
    (Y.submatrix id (Fin.castSucc : Fin 2 → Fin 3)) (by norm_num) (by norm_num)
  refine ⟨Q, hQ, hQX, ?_⟩
  have hmv : ∀ {q : ℕ} (Z : LkM 6 q) (s : Fin 6) (j : Fin q),
      (Q * (Qᴴ * Z)) s j = ((Q * Qᴴ) *ᵥ fun r => Z r j) s := by
    intro q Z s j
    rw [← Matrix.mul_assoc]
    rfl
  ext s j
  induction j using Fin.lastCases with
  | last =>
    have h5 : (fun r => Y r (Fin.last 2)) = fun r => X r (Fin.last 2) := funext fun r => hcol r
    rw [hmv, h5, ← hmv X s (Fin.last 2), hQX]
    exact (hcol s).symm
  | cast k =>
    have h6 := congrFun (congrFun hQY s) k
    rw [hmv] at h6
    rw [hmv]
    exact h6

/-- Case `σ₃ = 0`: compress to 5 dimensions and pad; the spread `s₃` disappears. -/
theorem lk_drop (L : ℝ) (hL : 1 < L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hB : 0 < lkB l c) (hatt : lkF l X Y = L * lkB l c)
    (hT : TotalBound 6 L) (h2 : c 2 = 1) : Nonempty Extremiser := by
  have hp' := hp
  obtain ⟨-, hc, hc0, hX, hY, hXY⟩ := hp'
  have hL0 : 0 < L := by linarith
  obtain ⟨Q, hQ, hQX, hQY⟩ := lk_five X Y hX hY c hXY h2
  have hA := lkD_herm l
  have hA5 := isHermitian_conjTranspose_mul_mul Q hA
  have hP := lkPad_herm Q _ hA5 ((eigs _ hA5).getD (5 / 2) 0)
  have hsp := lk_pad_spread (by norm_num) Q hQ _ hA5 hP
  have hs5 : spread _ hA5 3 = 0 := spread_eq_zero _ hA5 3 (by norm_num)
  have hs3 : spread _ hP 3 = 0 :=
    le_antisymm ((hsp 3).trans hs5.le) (sp_spread_nonneg _ hP 3)
  have hform : ∀ Z : LkM 6 3, Q * (Qᴴ * Z) = Z →
      Zᴴ * lkPad Q (Qᴴ * lkD l * Q) ((eigs _ hA5).getD (5 / 2) 0) * Z = Zᴴ * lkD l * Z := by
    intro Z hZ
    rw [← lk_compress_form (lkPad Q (Qᴴ * lkD l * Q) ((eigs _ hA5).getD (5 / 2) 0)) Q Z Z hZ hZ,
      lkPad_compress Q hQ, lk_compress_form (lkD l) Q Z Z hZ hZ]
  have hXA := isHermitian_conjTranspose_mul_mul X hP
  have hYA := isHermitian_conjTranspose_mul_mul Y hP
  have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  have ht : total _ X Y hXA hYA = L * lkB l c := by
    rw [← hatt]
    unfold total lkF
    rw [lk_eigs_congr (hform X hQX) hXA (lk_hh l X), lk_eigs_congr (hform Y hQY) hYA (lk_hh l Y)]
  have hb1 : bound _ X Y hP hM ≤ lkB l c := by
    rw [← lk_bound_B l c X Y hp hA hM]
    unfold bound
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      ((hsp (j + 1)).trans (spread_compression_proved (lkD l) hA Q hQ hA5 (j + 1)))
      (lk_sines_nonneg X Y hM j (Finset.mem_range.1 hj))
  have hb2 := hT _ X Y hP hXA hYA hM hX hY
  rw [ht] at hb2
  have hb3 : bound _ X Y hP hM = lkB l c := le_antisymm hb1 (le_of_mul_le_mul_left hb2 hL0)
  exact lk_build _ X Y c L hP hXA hYA hM hX hY hXY hc0 hc hL hs3 (by rw [hb3]; exact hB)
    (by rw [ht, hb3]) hT

/-- **LINK 2** (statement `ExtremiserExists`). -/
theorem extremiserExists_proved : ExtremiserExists := by
  intro hno
  obtain ⟨L, l, c, X, Y, hL, hp, hB, hatt, hT⟩ := lk_max hno
  have hp' := hp
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp'
  rcases (lk_cos_le X Y c hX hY hXY 2).eq_or_lt with h2 | h2
  · exact lk_drop L hL l c X Y hp hB hatt hT h2
  · have hs2 : 0 < lkS c 2 := Real.sqrt_pos.2 (by
      nlinarith [mul_pos (sub_pos.2 h2) (by linarith [hc0 2] : (0 : ℝ) < 1 + c 2)])
    have h32 : l 3 ≤ l 2 := hl (by decide)
    have hgap : l 2 - l 3 = 0 := by
      rcases h32.eq_or_lt with h3 | h3
      · rw [h3, sub_self]
      · exact (lk_no_gap L hL l c X Y hp hatt hT hs2 h3).elim
    have hA := lkD_herm l
    have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
    have hs : spread (lkD l) hA 3 = 0 := by
      unfold spread
      rw [if_pos (by norm_num)]
      refine Eq.trans ?_ hgap
      exact congrArg₂ (· - ·) (lk_diag_eig l hl hA 2) (lk_diag_eig l hl hA 3)
    exact lk_build (lkD l) X Y c L hA (lk_hh l X) (lk_hh l Y) hM hX hY hXY hc0 hc hL hs
      (by rw [lk_bound_B l c X Y hp]; exact hB)
      (by rw [lk_total_F, lk_bound_B l c X Y hp]; exact hatt) hT

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.LinksB

section -- RitzK3.MultipliersA

/-
LINK 3, part A. The counting lemma used for steps 4, 6 and 12, and its trace form.
Helper names start with `ml`.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Matrices with columns chosen from two matrices -/

/-- Column `l` is that of `U` if `p l`, otherwise that of `W`. -/
def mlCol {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) : LkM d 3 :=
  Matrix.of fun i l => if p l then U i l else W i l

/-- The part of `w` on the columns with `p`. -/
def mlSel (p : Fin 3 → Bool) (w : Fin 3 → ℂ) : Fin 3 → ℂ := fun l => if p l then w l else 0

theorem mlCol_mulVec {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) (w : Fin 3 → ℂ) :
    mlCol p U W *ᵥ w = U *ᵥ mlSel p w + W *ᵥ mlSel (fun l => !p l) w := by
  funext i
  show ∑ l, mlCol p U W i l * w l = ∑ l, U i l * mlSel p w l + ∑ l, W i l * mlSel _ w l
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases h : p l <;> simp [mlCol, mlSel, h]

theorem mlCol_diag {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) (A : LkM d d) (l : Fin 3) :
    ((mlCol p U W)ᴴ * A * mlCol p U W) l l =
      if p l then (Uᴴ * A * U) l l else (Wᴴ * A * W) l l := by
  cases h : p l <;> simp [mlCol, Matrix.mul_apply, h]

theorem mlCol_flip {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) :
    mlCol (fun l => !p l) U W = mlCol p W U := by
  ext i l
  cases h : p l <;> simp [mlCol, h]

theorem ml_sel_iso {q : Fin 3 → Bool} {F : LkM 3 3}
    (hF : ∀ l m, q l = true → q m = true → (Fᴴ * F) l m = if l = m then 1 else 0)
    (w : Fin 3 → ℂ) (hw : ∀ l, q l = false → w l = 0) : lkN (F *ᵥ w) = lkN w := by
  show lkR (F *ᵥ w) (F *ᵥ w) = lkR w w
  rw [lkR_comm, lkR_mulVec, mulVec_mulVec, lkR_sum, lkR_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases h : q l
  · rw [hw l h]
    simp
  · have h1 : ((Fᴴ * F) *ᵥ w) l = w l := by
      show ∑ m, (Fᴴ * F) l m * w m = w l
      rw [Finset.sum_eq_single l]
      · rw [hF l l h h, if_pos rfl, one_mul]
      · intro m _ hm
        cases h2 : q m
        · rw [hw m h2, mul_zero]
        · rw [hF l m h h2, if_neg (Ne.symm hm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ l) h
    rw [h1]

/-! ## 2. The count -/

/-- Data for one level: eigenvalue number `e` of `± D` is at most `sig`. -/
def MlLevel (c : Fin 3 → ℝ) (F F' : LkM 3 3) (sig : ℝ) (e : ℕ) : Prop :=
  ∃ (T r cc : Fin 3 → ℝ) (B : Finset (Fin 3)), (∀ i, 0 < T i) ∧ (∀ l, r l ≠ 0) ∧
    lkD T * F = F' * lkD r ∧ (∀ i, 0 ≤ cc i ∧ cc i ≤ 1 ∧ Real.sqrt (1 - cc i ^ 2) ≤ sig) ∧
    (∀ i j l, F i l ≠ 0 → F j l ≠ 0 → cc i = cc j) ∧ B.card ≤ e ∧
    ∀ i, i ∉ B → 2 * c i * T i = cc i * (1 + T i ^ 2)

/-- `F`, `F'` have orthonormal columns within each sign class. -/
def MlOrth (p : Fin 3 → Bool) (F : LkM 3 3) : Prop :=
  ∀ l m, p l = p m → (Fᴴ * F) l m = if l = m then 1 else 0

theorem ml_count {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (p : Fin 3 → Bool) (F F' : LkM 3 3)
    (hF : MlOrth p F) (hF' : MlOrth p F') (sig : ℝ) (e : ℕ) (he : e < d)
    (hL : MlLevel c F F' sig e) :
    (eigs _ (lk_gram_diff_herm (mlCol p (X * F) (Y * F')) (mlCol p (Y * F') (X * F)))).getD e 0 ≤
      sig := by
  obtain ⟨T, r, cc, B, hT, hr, hTF, hcc, hcpl, hB, hlev⟩ := hL
  obtain ⟨sg, hsg⟩ : ∃ sg : Fin 3 → ℝ, ∀ i, sg i = Real.sqrt (1 - cc i ^ 2) := ⟨_, fun i => rfl⟩
  have hsg0 : ∀ i, 0 ≤ sg i := fun i => by rw [hsg i]; exact Real.sqrt_nonneg _
  have hsig : ∀ i, sg i ≤ sig := fun i => by rw [hsg i]; exact (hcc i).2.2
  have hsig0 : 0 ≤ sig := (hsg0 0).trans (hsig 0)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 → ℝ, ∀ i, k i = cc i / (1 + sg i) := ⟨_, fun i => rfl⟩
  have hkk : ∀ i, k i * cc i = 1 - sg i ∧ k i ^ 2 * (1 + sg i) = 1 - sg i ∧
      cc i * (1 + k i ^ 2) = 2 * k i := by
    intro i
    have h1 : (0 : ℝ) < 1 + sg i := by linarith [hsg0 i]
    have h2 : k i * (1 + sg i) = cc i := by rw [hk i]; exact div_mul_cancel₀ _ h1.ne'
    have h : cc i ^ 2 + sg i ^ 2 = 1 := by
      rw [hsg i]; exact lk_sqrt_sq _ (hcc i).1 (hcc i).2.1
    have h3 : k i * cc i = 1 - sg i := by
      apply mul_right_cancel₀ h1.ne'
      linear_combination cc i * h2 + h
    have h4 : k i ^ 2 * (1 + sg i) = 1 - sg i := by linear_combination k i * h2 + h3
    exact ⟨h3, h4, by linear_combination (-(1 + k i ^ 2)) * h2 + k i * h4⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin 3 → ℝ, ∀ i l, F i l ≠ 0 → k i = K l := by
    have h : ∀ l, ∃ x : ℝ, ∀ i, F i l ≠ 0 → k i = x := by
      intro l
      by_cases h : ∃ i, F i l ≠ 0
      · obtain ⟨i, hi⟩ := h
        refine ⟨k i, fun j hj => ?_⟩
        rw [hk, hk, hsg, hsg, hcpl j i l hj hi]
      · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h⟩
    choose K hK using h
    exact ⟨K, fun i l => hK l i⟩
  have hKF : lkD k * F = F * lkD K := by
    ext i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : F i l = 0
    · rw [h, mul_zero, zero_mul]
    · rw [hK i l h, mul_comm]
  have eT : ∀ w, F' *ᵥ (lkD r *ᵥ w) = lkD T *ᵥ (F *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, hTF]
  have eK : ∀ w, F *ᵥ (lkD K *ᵥ w) = lkD k *ᵥ (F *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, hKF]
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → Bool, q = fun l => !p l := ⟨_, rfl⟩
  have hqt : ∀ l, q l = true → p l = false := fun l h => by simpa [hq] using h
  have hqf : ∀ l, q l = false → p l = true := fun l h => by simpa [hq] using h
  have ip : ∀ (G : LkM 3 3), MlOrth p G → ∀ w, (∀ l, p l = false → w l = 0) →
      lkN (G *ᵥ w) = lkN w := fun G hG w hw =>
    ml_sel_iso (q := p) (fun l m h1 h2 => hG l m (h1.trans h2.symm)) w hw
  have iq : ∀ (G : LkM 3 3), MlOrth p G → ∀ w, (∀ l, p l = true → w l = 0) →
      lkN (G *ᵥ w) = lkN w := fun G hG w hw =>
    ml_sel_iso (q := q) (fun l m h1 h2 => hG l m ((hqt l h1).trans (hqt m h2).symm)) w
      (fun l h => hw l (hqf l h))
  -- the two halves
  obtain ⟨u, hu⟩ : ∃ u : (Fin 3 → ℂ) → Fin 3 → ℂ, ∀ s, u s = F *ᵥ mlSel p s := ⟨_, fun s => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (Fin 3 → ℂ) → Fin 3 → ℂ, ∀ s, v s = F *ᵥ mlSel q s := ⟨_, fun s => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 3 → (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ∀ i s, φ i s = u s i - (k i : ℂ) * v s i := by
    refine ⟨fun i => lkCo (F * lkD (fun l => if p l then 1 else 0)) i -
      (k i : ℂ) • lkCo (F * lkD (fun l => if p l then 0 else 1)) i, fun i s => ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, lkCo_apply, lkCo_apply, hu, hv,
      ← mulVec_mulVec, ← mulVec_mulVec, smul_eq_mul]
    congr 3
    · congr 1
      funext l
      rw [mulVec_diagonal]
      cases h : p l <;> simp [mlSel, h]
    · congr 1
      funext l
      rw [mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hq, h]
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule ℂ (Fin 3 → ℂ),
      S = LinearMap.ker (LinearMap.pi fun i : B => φ i) := ⟨_, rfl⟩
  have hSd : 3 ≤ e + Module.finrank ℂ S := by
    have h := lk_ker_dim (fun i : B => φ i)
    rw [← hSdef, Module.finrank_fin_fun, Fintype.card_coe] at h
    omega
  have hS : ∀ s ∈ S, ∀ i ∈ B, u s i = (k i : ℂ) * v s i := by
    intro s hs i hi
    rw [hSdef, LinearMap.mem_ker] at hs
    have h := congrFun hs ⟨i, hi⟩
    have h' : φ i s = 0 := h
    rw [hφ] at h'
    exact sub_eq_zero.1 h'
  obtain ⟨up, hup⟩ : ∃ up : S →ₗ[ℂ] (Fin 3 → ℂ), ∀ (s : S) l, up s l =
      if p l then (s : Fin 3 → ℂ) l else (r l : ℂ) * (s : Fin 3 → ℂ) l := by
    refine ⟨(lkD fun l => if p l then 1 else r l).mulVecLin ∘ₗ S.subtype, fun s l => ?_⟩
    show ((lkD fun l => if p l then 1 else r l) *ᵥ (s : Fin 3 → ℂ)) l = _
    rw [mulVec_diagonal]
    cases h : p l <;> simp [h]
  obtain ⟨um, hum⟩ : ∃ um : S →ₗ[ℂ] (Fin 3 → ℂ), ∀ (s : S) l, um s l =
      if p l then -((r l : ℂ) * ((K l : ℂ) * (s : Fin 3 → ℂ) l)) else
        -((K l : ℂ) * (s : Fin 3 → ℂ) l) := by
    refine ⟨(lkD fun l => if p l then -(r l * K l) else -K l).mulVecLin ∘ₗ S.subtype,
      fun s l => ?_⟩
    show ((lkD fun l => if p l then -(r l * K l) else -K l) *ᵥ (s : Fin 3 → ℂ)) l = _
    rw [mulVec_diagonal]
    cases h : p l <;> simp [h, mul_assoc]
  have hw : ∀ s : S, mlCol p (X * F) (Y * F') *ᵥ up s + mlCol p (Y * F') (X * F) *ᵥ um s =
      X *ᵥ (fun i => u s i - (k i : ℂ) * v s i) +
        Y *ᵥ (fun i => (T i : ℂ) * (v s i - (k i : ℂ) * u s i)) := by
    intro s
    have a1 : mlSel p (up s) = mlSel p s := by
      funext l
      cases h : p l <;> simp [mlSel, hup, h]
    have a2 : mlSel q (up s) = lkD r *ᵥ mlSel q s := by
      funext l
      rw [mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hup, hq, h]
    have a3 : mlSel p (um s) = -(lkD r *ᵥ (lkD K *ᵥ mlSel p s)) := by
      funext l
      rw [Pi.neg_apply, mulVec_diagonal, mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hum, h]
    have a4 : mlSel q (um s) = -(lkD K *ᵥ mlSel q s) := by
      funext l
      rw [Pi.neg_apply, mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hum, hq, h]
    have b1 : (fun i => u s i - (k i : ℂ) * v s i) = u s - lkD k *ᵥ v s := by
      funext i
      rw [Pi.sub_apply, mulVec_diagonal]
    have b2 : (fun i => (T i : ℂ) * (v s i - (k i : ℂ) * u s i)) =
        lkD T *ᵥ v s - lkD T *ᵥ (lkD k *ᵥ u s) := by
      funext i
      rw [Pi.sub_apply, mulVec_diagonal, mulVec_diagonal, mulVec_diagonal]
      ring
    rw [mlCol_mulVec, mlCol_mulVec, ← hq, a1, a2, a3, a4, b1, b2, mulVec_neg, mulVec_neg,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, eT, eT, eK, eK, ← hu,
      ← hv, mulVec_sub, mulVec_sub]
    abel
  have hsplit : ∀ x a b : Fin 3 → ℂ, (∀ l, x l = if p l then a l else b l) →
      (∀ l, p l = false → a l = 0) → (∀ l, p l = true → b l = 0) → lkN x = lkN a + lkN b := by
    intro x a b h1 h2 h3
    rw [lkN_sum, lkN_sum, lkN_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1 l]
    cases h : p l
    · rw [h2 l h]; simp
    · rw [h3 l h]; simp
  have hdiff : ∀ s : S, lkN (up s) - lkN (um s) =
      ∑ i, (((u s i).re ^ 2 + (u s i).im ^ 2) * (1 - k i ^ 2 * T i ^ 2) +
        ((v s i).re ^ 2 + (v s i).im ^ 2) * (T i ^ 2 - k i ^ 2)) := by
    intro s
    have n1 : lkN (up s) = lkN (u s) + lkN (lkD T *ᵥ v s) := by
      rw [hsplit (up s) (mlSel p s) (lkD r *ᵥ mlSel q s), hu, hv, ip F hF, ← eT, iq F' hF']
      · intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
      · intro l h; simp [mlSel, h]
      · intro l
        rw [mulVec_diagonal]
        cases h : p l <;> simp [mlSel, hup, hq, h]
      · intro l h; simp [mlSel, h]
      · intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
    have n2 : lkN (um s) = lkN (lkD T *ᵥ (lkD k *ᵥ u s)) + lkN (lkD k *ᵥ v s) := by
      rw [hsplit (um s) (lkD r *ᵥ (lkD K *ᵥ mlSel p fun l => -(s : Fin 3 → ℂ) l))
        (lkD K *ᵥ mlSel q fun l => -(s : Fin 3 → ℂ) l)]
      · have g1 : lkN (lkD T *ᵥ (lkD k *ᵥ u s)) =
            lkN (lkD r *ᵥ (lkD K *ᵥ mlSel p (s : Fin 3 → ℂ))) := by
          rw [hu, ← eK, ← eT, ip F' hF']
          intro l h; rw [mulVec_diagonal, mulVec_diagonal]; simp [mlSel, h]
        have g2 : lkN (lkD k *ᵥ v s) = lkN (lkD K *ᵥ mlSel q (s : Fin 3 → ℂ)) := by
          rw [hv, ← eK, iq F hF]
          intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
        rw [g1, g2, lkN_sum, lkN_sum, lkN_sum, lkN_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
        · simp only [mulVec_diagonal]
          cases h : p l <;> simp [mlSel, h]
        · simp only [mulVec_diagonal]
          cases h : p l <;> simp [mlSel, hq, h]
      · intro l
        simp only [mulVec_diagonal]
        cases h : p l <;> simp [mlSel, hum, hq, h]
      · intro l h; rw [mulVec_diagonal, mulVec_diagonal]; simp [mlSel, h]
      · intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
    rw [n1, n2, lkN_sum, lkN_sum, lkN_sum, lkN_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hcond : ∀ s : S, ∀ i, 2 * c i * T i = cc i * (1 + T i ^ 2) ∨
      ((u s i).re = k i * (v s i).re ∧ (u s i).im = k i * (v s i).im) := by
    intro s i
    by_cases hi : i ∈ B
    · right
      rw [hS s s.2 i hi, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨rfl, rfl⟩
    · exact Or.inl (hlev i hi)
  obtain ⟨z, hz⟩ : ∃ z : S → Fin 3 → ℝ, ∀ s i, z s i =
      ((u s i).re ^ 2 + (u s i).im ^ 2) * (1 - k i ^ 2 * T i ^ 2) +
        ((v s i).re ^ 2 + (v s i).im ^ 2) * (T i ^ 2 - k i ^ 2) := ⟨_, fun s i => rfl⟩
  have hest : ∀ s : S, lkN (mlCol p (X * F) (Y * F') *ᵥ up s + mlCol p (Y * F') (X * F) *ᵥ um s) =
      ∑ i, sg i * z s i := by
    intro s
    rw [hw s, lk_two_norm X Y hX hY c hXY]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [hz]
    exact lk_scal _ _ _ _ (T i) (c i) (cc i) (sg i) (k i) (hkk i).1 (hkk i).2.1 (hkk i).2.2
      (hcond s i)
  have hz0 : ∀ s i, 0 ≤ z s i := by
    intro s i
    rw [hz]
    rcases (hsg0 i).eq_or_lt with h0 | hpos
    · obtain ⟨k1, k2, -⟩ := hkk i
      rw [← h0, sub_zero] at k1
      rw [← h0, sub_zero, add_zero, mul_one] at k2
      exact lk_scal_zero _ _ _ _ (T i) (c i) (cc i) (k i) (hc1 i) (hT i).le (hcc i).1 k1 k2
        (hcond s i)
    · refine (mul_nonneg_iff_of_pos_left hpos).1 ?_
      rw [← lk_scal _ _ _ _ (T i) (c i) (cc i) (sg i) (k i) (hkk i).1 (hkk i).2.1 (hkk i).2.2
        (hcond s i)]
      have q1 := sq_nonneg (((u s i).re - k i * (v s i).re) +
        c i * (T i * ((v s i).re - k i * (u s i).re)))
      have q2 := sq_nonneg (((u s i).im - k i * (v s i).im) +
        c i * (T i * ((v s i).im - k i * (u s i).im)))
      have hci : 0 ≤ c i := hc0 i
      have h1 : 0 ≤ 1 - c i ^ 2 := by nlinarith [hc1 i]
      have q3 := mul_nonneg h1 (sq_nonneg (T i * ((v s i).re - k i * (u s i).re)))
      have q4 := mul_nonneg h1 (sq_nonneg (T i * ((v s i).im - k i * (u s i).im)))
      linarith
  refine lk_count _ _ _ sig hsig0 up um ?_ (fun s => ?_) (fun s => ?_) e he hSd
  · intro s h1 _
    refine Subtype.ext (funext fun l => ?_)
    have h2 := congrFun h1 l
    rw [hup] at h2
    cases h : p l
    · rw [h] at h2
      exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (hr l))
    · rw [h] at h2
      exact h2
  · rw [hest s, hdiff s, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hz]
    exact mul_le_mul_of_nonneg_right (hsig i) (hz0 s i)
  · have h := hdiff s
    have h1 : 0 ≤ lkN (up s) - lkN (um s) := by
      rw [h]
      exact Finset.sum_nonneg fun i _ => by rw [← hz]; exact hz0 s i
    linarith

/-! ## 3. The trace form -/

/-- **Trace bound from levels.** -/
theorem ml_key {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (p : Fin 3 → Bool) (F F' : LkM 3 3) (hF : MlOrth p F)
    (hF' : MlOrth p F') (tau : ℕ → ℝ) (htau : Antitone tau) (htau0 : ∀ j, 0 ≤ tau j)
    (hL : ∀ e, e < 3 → MlLevel c F F' (tau e) e) :
    ∑ l, (if p l then (1 : ℝ) else -1) *
      (((Fᴴ * (Xᴴ * A * X) * F) l l).re - ((F'ᴴ * (Yᴴ * A * Y) * F') l l).re) ≤
        ∑ j ∈ Finset.range 3, spread A hA (j + 1) * tau j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hg : ∀ (Z : LkM d 3) (G : LkM 3 3), Zᴴ * Z = 1 → MlOrth p G → ∀ l,
      ((Z * G)ᴴ * (1 : LkM d d) * (Z * G)) l l = 1 := by
    intro Z G hZ hG l
    rw [Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ,
      Matrix.one_mul, hG l l rfl, if_pos rfl]
  have htr : ∀ U W : LkM d 3, (∀ l, (Uᴴ * (1 : LkM d d) * U) l l = 1) →
      (∀ l, (Wᴴ * (1 : LkM d d) * W) l l = 1) →
      ((mlCol p U W)ᴴ * mlCol p U W).trace = 3 := by
    intro U W h1 h2
    have h3 : ∀ l, ((mlCol p U W)ᴴ * mlCol p U W) l l = 1 := by
      intro l
      have h := mlCol_diag p U W 1 l
      rw [Matrix.mul_one] at h
      rw [h, h1, h2, ite_self]
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply,
      Matrix.diag_apply, h3, h3, h3]
    norm_num
  have h := lk_traceT A hA (mlCol p (X * F) (Y * F')) (mlCol p (Y * F') (X * F)) hd
    (by rw [htr _ _ (hg X F hX hF) (hg Y F' hY hF'), htr _ _ (hg Y F' hY hF') (hg X F hX hF)])
    tau htau htau0
    (fun e he => ml_count X Y hX hY c hXY hc0 hc1 p F F' hF hF' _ e (by omega) (hL e he))
    (fun e he => by
      have h1 := ml_count X Y hX hY c hXY hc0 hc1 (fun l => !p l) F F'
        (fun l m h => hF l m (Bool.not_inj h)) (fun l m h => hF' l m (Bool.not_inj h)) _ e
        (by omega) (hL e he)
      rw [lk_eigs_congr (by rw [mlCol_flip, mlCol_flip]) _ (lk_gram_diff_herm _ _)] at h1
      exact h1)
  refine le_trans (le_of_eq ?_) h
  rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, mlCol_diag, mlCol_diag, lk_trace_mul, lk_trace_mul]
  cases h : p l <;> simp

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.MultipliersA

section -- RitzK3.MultipliersB

/-
LINK 3, part B. Steps 4 and 6, equal signs, and the limit to right angles.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-- Singular frame of `diag t` on an isometry, for any positive `t`. -/
theorem ml_sframe (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) {m : ℕ} (P : LkM 3 m) (hP : Pᴴ * P = 1) :
    ∃ (V : LkM m m) (r : Fin m → ℝ) (B : LkM 3 m), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Bᴴ * B = 1 ∧
      lkD t * (P * V) = B * lkD r ∧ ∀ j, 0 < r j := by
  obtain ⟨V, lam, -, -, hV1, hV2, hd⟩ :=
    sp_diag _ (isHermitian_conjTranspose_mul_self (lkD t * P))
  have hPV : (P * V)ᴴ * (P * V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hV1]
  have hgram : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) = lkD lam := by
    have h1 : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) =
        Vᴴ * ((lkD t * P)ᴴ * (lkD t * P)) * V := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h3 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hd, h3, hV1, Matrix.one_mul, Matrix.mul_one]
  have hpos : ∀ j, 0 < lam j := by
    intro j
    have h1 := lk_col (P * V) j
    rw [hPV, Matrix.one_apply_eq, Complex.one_re] at h1
    have h2 := lkN_pos _ (lk_diag_ne ht _ h1)
    have h3 := lk_col (lkD t * (P * V)) j
    rw [hgram, lkD_app, Complex.ofReal_re] at h3
    rw [← h3]
    exact h2
  obtain ⟨r, hr⟩ : ∃ r : Fin m → ℝ, ∀ j, r j = Real.sqrt (lam j) := ⟨_, fun j => rfl⟩
  have hr0 : ∀ j, 0 < r j := fun j => by rw [hr]; exact Real.sqrt_pos.2 (hpos j)
  have hr2 : ∀ j, lam j = r j * r j := fun j => by rw [hr, Real.mul_self_sqrt (hpos j).le]
  refine ⟨V, r, lkD t * (P * V) * lkD fun j => (r j)⁻¹, hV1, hV2, ?_, ?_, hr0⟩
  · have h1 : (lkD t * (P * V) * lkD fun j => (r j)⁻¹)ᴴ *
        (lkD t * (P * V) * lkD fun j => (r j)⁻¹) =
        (lkD fun j => (r j)⁻¹) * ((lkD t * (P * V))ᴴ * (lkD t * (P * V))) *
          lkD fun j => (r j)⁻¹ := by
      rw [conjTranspose_mul (lkD t * (P * V)), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hgram, lkD_mul, lkD_mul]
    refine lkD_one _ fun j => ?_
    have h2 := (hr0 j).ne'
    rw [hr2 j]
    field_simp
  · rw [Matrix.mul_assoc _ (lkD fun j => (r j)⁻¹), lkD_mul,
      lkD_one _ fun j => inv_mul_cancel₀ (hr0 j).ne', Matrix.mul_one]

/-- Transport with a singular frame. -/
theorem ml_tr (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (I : Finset (Fin 3)) (m : ℕ) (hI : I.card = m) :
    ∃ (a b : LkM 3 m) (r : Fin m → ℝ), aᴴ * a = 1 ∧ bᴴ * b = 1 ∧ (∀ j, 0 < r j) ∧
      lkD t * a = b * lkD r ∧
      ∑ i ∈ I, ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) ≤
        ∑ l, (((aᴴ * H * a) l l).re - ((bᴴ * K * b) l l).re) := by
  obtain ⟨a, ha, htr⟩ := lk_transport H K hH hK t ht I m hI
  obtain ⟨V, r, B, hV1, hV2, hB, htB, hr⟩ := ml_sframe t ht a ha
  have h1 := htr B hB ⟨lkD r * Vᴴ, by
    rw [← Matrix.mul_assoc, ← htB, Matrix.mul_assoc, Matrix.mul_assoc a, hV2, Matrix.mul_one]⟩
  have h2 : ((a * V)ᴴ * H * (a * V)).trace = (aᴴ * H * a).trace := by
    have h3 : (a * V)ᴴ * H * (a * V) = Vᴴ * (aᴴ * H * a * V) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc _ V, hV2, Matrix.mul_one]
  refine ⟨a * V, B, r, ?_, hB, hr, htB, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, ha, Matrix.one_mul, hV1]
  · rw [← h2, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib] at h1
    exact h1

/-- **Three indices, any signs.** -/
theorem ml_three {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i)
    (tau : ℕ → ℝ) (htau : Antitone tau) (htau0 : ∀ j, 0 ≤ tau j)
    (hL : ∀ (F F' : LkM 3 3) (r : Fin 3 → ℝ), (∀ l, 0 < r l) → lkD t * F = F' * lkD r →
      ∀ e, e < 3 → MlLevel c F F' (tau e) e) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * tau j := by
  obtain ⟨h, hh⟩ : ∃ h : Fin 3 → ℝ, ∀ i, h i = (eigs _ hXA).getD (i : ℕ) 0 := ⟨_, fun i => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 3 → ℝ, ∀ i, κ i = (eigs _ hYA).getD (i : ℕ) 0 := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin 3), I = Finset.univ.filter fun i => κ i ≤ h i := ⟨_, rfl⟩
  have htot : total A X Y hXA hYA = ∑ i ∈ I, (h i - κ i) + ∑ i ∈ Iᶜ, (κ i - h i) := by
    have h1 : total A X Y hXA hYA = ∑ i, |h i - κ i| :=
      Finset.sum_congr rfl fun i _ => by rw [hh, hκ]
    rw [h1, ← Finset.sum_add_sum_compl I]
    congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · rw [hI, Finset.mem_filter] at hi
      exact abs_of_nonneg (sub_nonneg.2 hi.2)
    · rw [Finset.mem_compl, hI, Finset.mem_filter] at hi
      have h2 : h i < κ i := not_le.1 fun h3 => hi ⟨Finset.mem_univ i, h3⟩
      rw [abs_of_neg (sub_neg.2 h2), neg_sub]
  obtain ⟨m, hm⟩ : ∃ m, I.card = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Iᶜ.card = n := ⟨_, rfl⟩
  have hmn : m + n = 3 := by
    rw [← hm, ← hn, Finset.card_add_card_compl, Fintype.card_fin]
  obtain ⟨a, b, r, ha, hb, hr, hab, h1⟩ := ml_tr _ _ hXA hYA t ht I m hm
  obtain ⟨b2, a2, r2, hb2, ha2, hr2, hab2, h2⟩ :=
    ml_tr _ _ hYA hXA (fun i => (t i)⁻¹) (fun i => inv_pos.2 (ht i)) Iᶜ n hn
  have hab2' : lkD t * a2 = b2 * lkD fun l => (r2 l)⁻¹ := by
    have h3 : lkD t * (a2 * lkD r2) = b2 := by
      rw [← hab2, ← Matrix.mul_assoc, lkD_mul, lkD_one _ fun i => mul_inv_cancel₀ (ht i).ne',
        Matrix.one_mul]
    rw [← h3, Matrix.mul_assoc, Matrix.mul_assoc, lkD_mul,
      lkD_one _ fun i => mul_inv_cancel₀ (hr2 i).ne', Matrix.mul_one]
  let e : Fin 3 ≃ Fin m ⊕ Fin n := (finCongr hmn.symm).trans finSumFinEquiv.symm
  let F : LkM 3 3 := (fromCols a a2).submatrix id e
  let F' : LkM 3 3 := (fromCols b b2).submatrix id e
  let p : Fin 3 → Bool := fun l => (e l).isLeft
  let s : Fin 3 → ℝ := fun l => Sum.elim r (fun l => (r2 l)⁻¹) (e l)
  have horth : ∀ (u : LkM 3 m) (v : LkM 3 n), uᴴ * u = 1 → vᴴ * v = 1 →
      MlOrth p ((fromCols u v).submatrix id e) := by
    intro u v hu hv l l' hll
    have g : (((fromCols u v).submatrix id e)ᴴ * (fromCols u v).submatrix id e) l l' =
        ((fromCols u v)ᴴ * fromCols u v) (e l) (e l') := rfl
    have hinj : (l = l') ↔ (e l = e l') := e.injective.eq_iff.symm
    rw [g]
    simp only [hinj]
    have hll' : (e l).isLeft = (e l').isLeft := hll
    generalize e l = x at hll' ⊢
    generalize e l' = y at hll' ⊢
    rcases x with x | x <;> rcases y with y | y
    · have g2 : ((fromCols u v)ᴴ * fromCols u v) (Sum.inl x) (Sum.inl y) = (uᴴ * u) x y := rfl
      rw [g2, hu, Matrix.one_apply]
      simp only [Sum.inl.injEq]
    · simp at hll'
    · simp at hll'
    · have g2 : ((fromCols u v)ᴴ * fromCols u v) (Sum.inr x) (Sum.inr y) = (vᴴ * v) x y := rfl
      rw [g2, hv, Matrix.one_apply]
      simp only [Sum.inr.injEq]
  have hs : ∀ l, 0 < s l := by
    intro l
    show 0 < Sum.elim r (fun l => (r2 l)⁻¹) (e l)
    rcases e l with x | x
    · exact hr x
    · exact inv_pos.2 (hr2 x)
  have hTF : lkD t * F = F' * lkD s := by
    ext i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    show (t i : ℂ) * fromCols a a2 i (e l) =
      fromCols b b2 i (e l) * ((Sum.elim r (fun l => (r2 l)⁻¹) (e l) : ℝ) : ℂ)
    rcases e l with x | x
    · have g := congrFun (congrFun hab i) x
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g
      exact g
    · have g := congrFun (congrFun hab2' i) x
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g
      exact g
  have hkey := ml_key hd A hA X Y hX hY c hc0 hXY p F F' (horth a a2 ha ha2) (horth b b2 hb hb2)
    tau htau htau0 (hL F F' s hs hTF)
  refine le_trans ?_ hkey
  have hsum : ∑ l, (if p l then (1 : ℝ) else -1) *
      (((Fᴴ * (Xᴴ * A * X) * F) l l).re - ((F'ᴴ * (Yᴴ * A * Y) * F') l l).re) =
      ∑ x : Fin m ⊕ Fin n, (if x.isLeft then (1 : ℝ) else -1) *
        ((((fromCols a a2)ᴴ * (Xᴴ * A * X) * fromCols a a2) x x).re -
          (((fromCols b b2)ᴴ * (Yᴴ * A * Y) * fromCols b b2) x x).re) :=
    Equiv.sum_comp e fun x : Fin m ⊕ Fin n => (if x.isLeft then (1 : ℝ) else -1) *
        ((((fromCols a a2)ᴴ * (Xᴴ * A * X) * fromCols a a2) x x).re -
          (((fromCols b b2)ᴴ * (Yᴴ * A * Y) * fromCols b b2) x x).re)
  rw [hsum, Fintype.sum_sum_type, htot]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hh, hκ])) (h1.trans ?_)
    refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [Sum.isLeft_inl, if_pos rfl, one_mul]
    rfl
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hh, hκ])) (h2.trans ?_)
    refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [Sum.isLeft_inr, if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    rfl

/-- **Step 4** for `c 0 > 0`. -/
theorem ml_step4_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c 0 := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨t, -, ht1, hct⟩ := lk_mult c hc h0
  have ht : ∀ i, 0 < t i := fun i => zero_lt_one.trans_le (ht1 i)
  refine ml_three hd A hA X Y hX hY c hc0 hXY hXA hYA t ht (fun _ => lkTau c 0)
    (fun _ _ _ => le_rfl) (fun _ => lkTau_nonneg c 0) fun F F' r hr hF e _ => ?_
  exact ⟨t, r, fun _ => c 0, ∅, ht, fun l => (hr l).ne', hF,
    fun _ => ⟨hc0 0, hc1 0, le_of_eq (lkTau_of_lt c 0 (by norm_num)).symm⟩, fun _ _ _ _ _ => rfl,
    Nat.zero_le _, fun i _ => hct i⟩

/-- **Step 6** for `c 0 > 0`: at most two distinct angles. -/
theorem ml_step6_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (h2 : c 0 = c 1 ∨ c 1 = c 2)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨t, -, ht1, hct⟩ := lk_mult c hc h0
  have ht : ∀ i, 0 < t i := fun i => zero_lt_one.trans_le (ht1 i)
  refine ml_three hd A hA X Y hX hY c hc0 hXY hXA hYA t ht (lkTau c)
    (lkTau_antitone c hc hc0 hc1) (lkTau_nonneg c) fun F F' r hr hF e he => ?_
  have hlow : ∀ e : ℕ, lkTau c 0 ≤ lkTau c e → MlLevel c F F' (lkTau c e) e := fun e h =>
    ⟨t, r, fun _ => c 0, ∅, ht, fun l => (hr l).ne', hF,
      fun _ => ⟨hc0 0, hc1 0, (le_of_eq (lkTau_of_lt c 0 (by norm_num)).symm).trans h⟩,
      fun _ _ _ _ _ => rfl, Nat.zero_le _, fun i _ => hct i⟩
  -- the rescaled multiplier
  have hhigh : ∀ (e : ℕ) (j : Fin 3) (B : Finset (Fin 3)), Real.sqrt (1 - c j ^ 2) ≤ lkTau c e →
      B.card ≤ e → (∀ i, i ∉ B → t i = t j ∧ c i = c j) → MlLevel c F F' (lkTau c e) e := by
    intro e j B h1 hB h
    have hj := inv_pos.2 (ht j)
    refine ⟨fun i => (t j)⁻¹ * t i, fun l => (t j)⁻¹ * r l, fun _ => c j, B,
      fun i => mul_pos hj (ht i), fun l => (mul_pos hj (hr l)).ne', ?_,
      fun _ => ⟨hc0 j, hc1 j, h1⟩, fun _ _ _ _ _ => rfl, hB, fun i hi => ?_⟩
    · ext i l
      have g := congrFun (congrFun hF i) l
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g ⊢
      push_cast
      linear_combination ((t j : ℂ)⁻¹) * g
    · obtain ⟨g1, g2⟩ := h i hi
      simp only
      rw [g1, g2, inv_mul_cancel₀ (ht j).ne']
      ring
  interval_cases e
  · exact hlow 0 le_rfl
  · rcases h2 with h2 | h2
    · refine hlow 1 (le_of_eq ?_)
      rw [lkTau_of_lt c 0 (by norm_num), lkTau_of_lt c 1 (by norm_num)]
      show Real.sqrt (1 - c 0 ^ 2) = Real.sqrt (1 - c 1 ^ 2)
      rw [h2]
    · have h12 : t 2 = t 1 := by
        have g1 := hct 1
        have g2 := hct 2
        rw [← h2] at g2
        have g3 : (t 2 - t 1) * (c 0 * (t 1 + t 2) - 2 * c 1) = 0 := by linear_combination g1 - g2
        rcases mul_eq_zero.1 g3 with g4 | g4
        · linarith
        · have g5 : c 0 * (t 1 * t 2 - 1) = 0 := by linear_combination t 1 * g4 + g1
          have g6 := (mul_eq_zero.1 g5).resolve_left h0.ne'
          nlinarith [ht1 1, ht1 2, mul_nonneg (sub_nonneg.2 (ht1 1)) (sub_nonneg.2 (ht1 2))]
      refine hhigh 1 1 {0} (le_of_eq (lkTau_of_lt c 1 (by norm_num)).symm) (by simp) ?_
      intro i hi
      fin_cases i
      · simp at hi
      · exact ⟨rfl, rfl⟩
      · exact ⟨h12, h2.symm⟩
  · refine hhigh 2 2 {0, 1} (le_of_eq (lkTau_of_lt c 2 (by norm_num)).symm) (by simp) ?_
    intro i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · exact ⟨rfl, rfl⟩

/-! ## The limit `c 0 → 0` -/

/-- A bound on `total` for all tilted frames passes to the limit. -/
theorem ml_lim {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (R : ℝ) (h : ∀ (e : ℝ) (c' : Fin 3 → ℝ) (hH : ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian),
      (lkTilt X Y c e)ᴴ * lkTilt X Y c e = 1 → Xᴴ * lkTilt X Y c e = lkD c' → Monotone c' →
      0 < c' 0 → (∀ i, c i ≤ c' i) → (∀ i j, c i = c j → c' i = c' j) →
      total A X (lkTilt X Y c e) hXA hH ≤ R) : total A X Y hXA hYA ≤ R := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hH : ∀ e, ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian := fun e =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hYc := lkTilt_cont X Y c hc0
  have hcont : Continuous fun e => total A X (lkTilt X Y c e) hXA (hH e) := by
    refine continuous_finsetSum _ fun i _ => (continuous_const.sub ?_).abs
    exact lk_eigs_cont (fun e => (lkTilt X Y c e)ᴴ * A * lkTilt X Y c e)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  have h0 : total A X Y hXA hYA = total A X (lkTilt X Y c 0) hXA (hH 0) := by
    unfold total
    rw [lk_eigs_congr (by rw [lkTilt_zero]) (hH 0) hYA]
  rw [h0]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := lk_tilt X Y hX hY c hc hc0 hc1 hXY e he
  refine h e c' (hH e) h1 h2 h3 h4 h5 fun i j hij => ?_
  have h6 : ∀ l, (c' l : ℂ) = ((c l : ℂ) + ((|e| : ℝ) : ℂ)) *
      (((Real.sqrt (1 + 2 * |e| * c l + |e| ^ 2))⁻¹ : ℝ) : ℂ) := by
    intro l
    have h7 := congrFun (congrFun h2 l) l
    unfold lkTilt at h7
    rw [lkD_app, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, hX, hXY,
      Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, lkD_app,
      smul_eq_mul, mul_one] at h7
    exact h7.symm
  have h8 : (c' i : ℂ) = (c' j : ℂ) := by rw [h6, h6, hij]
  exact_mod_cast h8

theorem mlTau_le {c c' : Fin 3 → ℝ} (hc0 : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ c' i) (j : ℕ) :
    lkTau c' j ≤ lkTau c j := by
  unfold lkTau
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  by_cases hj : j < 3
  · rw [dif_pos hj, dif_pos hj]
    exact pow_le_pow_left₀ (hc0 _) (h _) 2
  · rw [dif_neg hj, dif_neg hj]

/-- **Step 4.** -/
theorem ml_step4 {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c 0 := by
  refine ml_lim A hA X Y hX hY c hc hc0 hXY hXA hYA _ fun e c' hH h1 h2 h3 h4 h5 _ => ?_
  refine (ml_step4_pos hd A hA X _ hX h1 c' h3 h4 h2 hXA hH).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 0) (sp_spread_nonneg A hA _)

/-- **Step 6.** -/
theorem ml_step6 {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (h2 : c 0 = c 1 ∨ c 1 = c 2)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  refine ml_lim A hA X Y hX hY c hc hc0 hXY hXA hYA _ fun e c' hH h1 g2 h3 h4 h5 h6 => ?_
  refine (ml_step6_pos hd A hA X _ hX h1 c' h3 h4 g2 (h2.imp (h6 0 1) (h6 1 2)) hXA hH).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 j) (sp_spread_nonneg A hA _)

/-- The two one-sided sums, for changes of one sign. -/
theorem ml_same_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    |∑ i : Fin 3, ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0)| ≤
      ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  have h1 := lk_same_sign A hA X Y hX hY c hc h0 hXY hXA hYA Finset.univ 3 (by simp) (by omega)
  have h2 := lk_same_sign A hA Y X hY hX c hc h0 (lk_cos_symm X Y c hXY) hYA hXA Finset.univ 3
    (by simp) (by omega)
  refine abs_le.2 ⟨?_, h1⟩
  rw [Finset.sum_sub_distrib] at h2 ⊢
  linarith

/-- **Equal signs.** -/
theorem ml_same {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    |∑ i : Fin 3, ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0)| ≤
      ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hH : ∀ e, ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian := fun e =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hYc := lkTilt_cont X Y c hc0
  have hcont : Continuous fun e => |∑ i : Fin 3, ((eigs _ hXA).getD (i : ℕ) 0 -
      (eigs _ (hH e)).getD (i : ℕ) 0)| := by
    refine (continuous_finsetSum _ fun i _ => continuous_const.sub ?_).abs
    exact lk_eigs_cont (fun e => (lkTilt X Y c e)ᴴ * A * lkTilt X Y c e)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  rw [← lk_eigs_congr (by rw [lkTilt_zero]) (hH 0) hYA]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := lk_tilt X Y hX hY c hc hc0 hc1 hXY e he
  refine (ml_same_pos hd A hA X _ hX h1 c' h3 h4 h2 hXA (hH e)).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 j) (sp_spread_nonneg A hA _)

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.MultipliersB

section -- RitzK3.MultipliersC

/-
LINK 3, part C. Step 12: a decoupled principal plane forces `F ≤ R`.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Sorted pairing -/

theorem ml_swap (a b x y : ℝ) (h1 : b ≤ a) (h2 : y ≤ x) :
    |a - x| + |b - y| ≤ |a - y| + |b - x| := by
  rcases abs_cases (a - x) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (b - y) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;>
    linarith [le_abs_self (a - y), neg_abs_le (a - y), le_abs_self (b - x), neg_abs_le (b - x)]

theorem ml_perm (h k : Fin 3 → ℝ) (hh : Antitone h) (hk : Antitone k) (π : Fin 3 ≃ Fin 3) :
    ∑ l, |h l - k l| ≤ ∑ l, |h l - k (π l)| := by
  have h01 : h 1 ≤ h 0 := hh (by decide)
  have h12 : h 2 ≤ h 1 := hh (by decide)
  have k01 : k 1 ≤ k 0 := hk (by decide)
  have k12 : k 2 ≤ k 1 := hk (by decide)
  have n01 : π 0 ≠ π 1 := fun e => absurd (π.injective e) (by decide)
  have n02 : π 0 ≠ π 2 := fun e => absurd (π.injective e) (by decide)
  have n12 : π 1 ≠ π 2 := fun e => absurd (π.injective e) (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have a1 := ml_swap _ _ _ _ h01 k01
  have a2 := ml_swap _ _ _ _ h01 k12
  have a3 := ml_swap _ _ _ _ h12 k01
  have a4 := ml_swap _ _ _ _ h12 k12
  have a5 := ml_swap _ _ _ _ h01 (k12.trans k01)
  have a6 := ml_swap _ _ _ _ h12 (k12.trans k01)
  generalize π 0 = x at n01 n02 ⊢
  generalize π 1 = y at n01 n12 ⊢
  generalize π 2 = z at n02 n12 ⊢
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
    | exact absurd rfl n01
    | exact absurd rfl n02
    | exact absurd rfl n12
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

theorem ml_sum3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ) :
    ∑ l, f l = f i + f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k
    decide
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, add_assoc]

theorem ml_cases3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  revert i j k l
  decide

/-! ## 2. Eigen-data of a 3 x 3 matrix with a decoupled index -/

def MlTwo (H : LkM 3 3) (hH : H.IsHermitian) (i j k : Fin 3) (η : Fin 3 → ℝ) (v w : Fin 3 → ℂ) :
    Prop :=
  (∃ σ : Fin 3 ≃ Fin 3, ∀ l : Fin 3, (eigs H hH).getD (l : ℕ) 0 = η (σ l)) ∧ η i = (H i i).re ∧
    v i = 0 ∧ w i = 0 ∧ lkN v = 1 ∧ lkN w = 1 ∧ lkR v (H *ᵥ v) = η j ∧ lkR w (H *ᵥ w) = η k ∧
    (∀ x : Fin 3 → ℂ, x i = 0 → lkN x = 1 → η k ≤ lkR x (H *ᵥ x) ∧ lkR x (H *ᵥ x) ≤ η j) ∧
    (H j j).re + (H k k).re = η j + η k

theorem ml_two (H : LkM 3 3) (hH : H.IsHermitian) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hd : ∀ l, l ≠ i → H i l = 0) : ∃ η v w, MlTwo H hH i j k η v w := by
  have hd' : ∀ l, l ≠ i → H l i = 0 := by
    intro l hl
    have h := congrFun (congrFun hH l) i
    rw [conjTranspose_apply, hd l hl, star_zero] at h
    exact h.symm
  obtain ⟨e, ei, ej, ek⟩ : ∃ e : Fin 3 ≃ Fin 1 ⊕ Fin 2, e i = Sum.inl 0 ∧ e j = Sum.inr 0 ∧
      e k = Sum.inr 1 := by
    clear hd hd'
    revert i j k
    decide
  have hM : (H.submatrix ![j, k] ![j, k]).IsHermitian := hH.submatrix _
  obtain ⟨U, μ, hμ, -, hU1, hU2, hdM⟩ := sp_diag _ hM
  obtain ⟨W, hW⟩ : ∃ W : LkM 3 3, W = (fromBlocks (1 : LkM 1 1) 0 0 U).submatrix e e := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Fin 3 → ℝ, η = fun l => Sum.elim (fun _ => (H i i).re) μ (e l) := ⟨_, rfl⟩
  have hreal : (((H i i).re : ℝ) : ℂ) = H i i := by
    have h := congrFun (congrFun hH i) i
    rw [conjTranspose_apply] at h
    exact Complex.conj_eq_iff_re.1 h
  have hWs : Wᴴ = (fromBlocks (1 : LkM 1 1) 0 0 Uᴴ).submatrix e e := by
    rw [hW, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_one,
      conjTranspose_zero, conjTranspose_zero]
  have hW1 : Wᴴ * W = 1 := by
    rw [hWs, hW, submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, hU1,
      fromBlocks_one, submatrix_one_equiv]
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.1 hW1
  have hD : lkD η = (fromBlocks (lkD fun _ : Fin 1 => (H i i).re) 0 0 (lkD μ)).submatrix e e := by
    rw [fromBlocks_diagonal, submatrix_diagonal_equiv]
    refine congrArg diagonal (funext fun l => ?_)
    have g : ∀ x : Fin 1 ⊕ Fin 2, ((Sum.elim (fun _ => (H i i).re) μ x : ℝ) : ℂ) =
        Sum.elim (fun _ : Fin 1 => (((H i i).re : ℝ) : ℂ)) (fun i => (μ i : ℂ)) x := by
      rintro (x | x) <;> rfl
    rw [hη]
    exact g (e l)
  have hHW : H = W * lkD η * Wᴴ := by
    rw [hWs, hW, hD, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    rw [← hdM]
    ext a b
    rw [submatrix_apply]
    rcases ml_cases3 hij hik hjk a with rfl | rfl | rfl <;>
      rcases ml_cases3 hij hik hjk b with rfl | rfl | rfl
    · rw [ei, fromBlocks_apply₁₁, lkD_app, hreal]
    · rw [ei, ej, fromBlocks_apply₁₂, hd _ hij.symm]; rfl
    · rw [ei, ek, fromBlocks_apply₁₂, hd _ hik.symm]; rfl
    · rw [ei, ej, fromBlocks_apply₂₁, hd' _ hij.symm]; rfl
    · rw [ej, fromBlocks_apply₂₂]; rfl
    · rw [ej, ek, fromBlocks_apply₂₂]; rfl
    · rw [ei, ek, fromBlocks_apply₂₁, hd' _ hik.symm]; rfl
    · rw [ej, ek, fromBlocks_apply₂₂]; rfl
    · rw [ek, fromBlocks_apply₂₂]; rfl
  have hηi : η i = (H i i).re := by rw [hη]; simp only [ei, Sum.elim_inl]
  have hηj : η j = μ 0 := by rw [hη]; simp only [ej, Sum.elim_inr]
  have hηk : η k = μ 1 := by rw [hη]; simp only [ek, Sum.elim_inr]
  have hjkη : η k ≤ η j := by rw [hηj, hηk]; exact hμ (by decide)
  have hWi : ∀ l, l ≠ i → W i l = 0 ∧ W l i = 0 := by
    intro l hl
    rw [hW, submatrix_apply, submatrix_apply, ei]
    rcases ml_cases3 hij hik hjk l with rfl | rfl | rfl
    · exact absurd rfl hl
    · rw [ej]; exact ⟨rfl, rfl⟩
    · rw [ek]; exact ⟨rfl, rfl⟩
  have hform : ∀ x : Fin 3 → ℂ, lkR x (H *ᵥ x) =
      ∑ l, η l * (((Wᴴ *ᵥ x) l).re ^ 2 + ((Wᴴ *ᵥ x) l).im ^ 2) := by
    intro x
    have h1 : H *ᵥ x = W *ᵥ (lkD η *ᵥ (Wᴴ *ᵥ x)) := by
      rw [mulVec_mulVec, mulVec_mulVec, ← hHW]
    rw [h1, lkR_mulVec, lkR_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hcol : ∀ m, lkN (fun s => W s m) = 1 ∧ lkR (fun s => W s m) (H *ᵥ fun s => W s m) = η m := by
    intro m
    have h1 : lkN (fun s => W s m) = 1 := by
      rw [lk_col, hW1, Matrix.one_apply_eq, Complex.one_re]
    refine ⟨h1, ?_⟩
    have h2 : Wᴴ *ᵥ (fun s => W s m) = fun l => if l = m then 1 else 0 := by
      funext l
      have h3 := congrFun (congrFun hW1 l) m
      rw [Matrix.one_apply] at h3
      exact h3
    rw [hform, h2, Finset.sum_eq_single m]
    · simp
    · intro l _ hl; simp [hl]
    · exact fun h => absurd (Finset.mem_univ m) h
  refine ⟨η, fun s => W s j, fun s => W s k, ?_, hηi, (hWi j hij.symm).1, (hWi k hik.symm).1,
    (hcol j).1, (hcol k).1, (hcol j).2, (hcol k).2, ?_, ?_⟩
  · refine ⟨Tuple.sort fun l => -η l, fun l => ?_⟩
    have hm := Tuple.monotone_sort fun l => -η l
    obtain ⟨-, g2, g3⟩ := sp_diag_reindex H W η (Tuple.sort fun l => -η l) hW1 hW2 hHW
    exact lk_eigs_of_diag H _ hH (fun l => η (Tuple.sort (fun l => -η l) l))
      (fun a b hab => neg_le_neg_iff.1 (hm hab)) g2 g3 l
  · intro x hx hx1
    have hy : (Wᴴ *ᵥ x) i = 0 := by
      show ∑ l, Wᴴ i l * x l = 0
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, hx, mul_zero]
      · rw [conjTranspose_apply, (hWi l hl).2, star_zero, zero_mul]
    have hn : lkN (Wᴴ *ᵥ x) = 1 := by
      rw [lk_iso Wᴴ (by rw [conjTranspose_conjTranspose]; exact hW2), hx1]
    rw [lkN_sum, ml_sum3 hij hik hjk, hy] at hn
    rw [hform, ml_sum3 hij hik hjk, hy]
    simp only [Complex.zero_re, Complex.zero_im] at hn ⊢
    have p1 : 0 ≤ ((Wᴴ *ᵥ x) j).re ^ 2 + ((Wᴴ *ᵥ x) j).im ^ 2 := by positivity
    have p2 : 0 ≤ ((Wᴴ *ᵥ x) k).re ^ 2 + ((Wᴴ *ᵥ x) k).im ^ 2 := by positivity
    generalize ((Wᴴ *ᵥ x) j).re ^ 2 + ((Wᴴ *ᵥ x) j).im ^ 2 = α at hn p1 ⊢
    generalize ((Wᴴ *ᵥ x) k).re ^ 2 + ((Wᴴ *ᵥ x) k).im ^ 2 = β at hn p2 ⊢
    obtain rfl : β = 1 - α := by linarith
    constructor <;> nlinarith [mul_nonneg p1 (sub_nonneg.2 hjkη), mul_nonneg p2 (sub_nonneg.2 hjkη)]
  · have h1 : H.trace = (lkD η).trace := by
      rw [hHW, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
    have h2 : ∑ l, (H l l).re = ∑ l, η l := by
      have h3 := congrArg Complex.re h1
      rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum] at h3
      simpa only [Matrix.diag_apply, lkD_app, Complex.ofReal_re] using h3
    rw [ml_sum3 hij hik hjk, ml_sum3 hij hik hjk, hηi] at h2
    linarith

/-! ## 3. Levels for a decoupled plane -/

theorem ml_dec_level (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j < k) (τ : ℝ) (hτ : 0 < τ)
    (hτc : 2 * c k * τ = c j * (1 + τ ^ 2)) (t : Fin 3 → ℝ) (ti : t i = 1) (tj : t j = 1)
    (tk : t k = τ) (F F' : LkM 3 3) (ρ : Fin 3 → ℝ)
    (hρ : ∀ l, ρ l ≠ 0) (hTF : lkD t * F = F' * lkD ρ)
    (hsupp : ∀ l m, F l m ≠ 0 → (l = i ↔ m = i)) (e : ℕ) (he : e < 3) :
    MlLevel c F F' (lkTau c e) e := by
  obtain ⟨E, hE⟩ : ∃ E : Fin 3, E = ⟨e, he⟩ := ⟨_, rfl⟩
  have hsig : ∀ x, c E ≤ x → Real.sqrt (1 - x ^ 2) ≤ lkTau c e := by
    intro x hx
    rw [lkTau_of_lt c e he, ← hE]
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (hc0 _) hx 2) 1)
  have ht : ∀ l, 0 < t l := by
    intro l
    rcases ml_cases3 hij hik hjk.ne l with rfl | rfl | rfl
    · rw [ti]; exact one_pos
    · rw [tj]; exact one_pos
    · rw [tk]; exact hτ
  obtain ⟨s, b, hs, hb0, hb1, hbE, hbj, hbk⟩ : ∃ s b : ℝ, 0 < s ∧ 0 ≤ b ∧ b ≤ 1 ∧ c E ≤ b ∧
      (E ≤ j → 2 * c j * (s * 1) = b * (1 + (s * 1) ^ 2)) ∧
      (E ≤ k → 2 * c k * (s * τ) = b * (1 + (s * τ) ^ 2)) := by
    by_cases h1 : E ≤ j
    · refine ⟨1, c j, one_pos, hc0 j, hc1 j, hc h1, fun _ => by ring, fun _ => ?_⟩
      rw [one_mul]; exact hτc
    · by_cases h2 : E ≤ k
      · refine ⟨τ⁻¹, c k, inv_pos.2 hτ, hc0 k, hc1 k, hc h2, fun h => absurd h h1, fun _ => ?_⟩
        rw [inv_mul_cancel₀ hτ.ne']; ring
      · exact ⟨1, c E, one_pos, hc0 _, hc1 _, le_rfl, fun h => absurd h h1, fun h => absurd h h2⟩
  obtain ⟨a, ha0, ha1, haE, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ c E ≤ a ∧
      (E ≤ i → 2 * c i * 1 = a * (1 + (1 : ℝ) ^ 2)) := by
    by_cases h1 : E ≤ i
    · exact ⟨c i, hc0 i, hc1 i, hc h1, fun _ => by ring⟩
    · exact ⟨c E, hc0 _, hc1 _, le_rfl, fun h => absurd h h1⟩
  refine ⟨fun l => if l = i then 1 else s * t l, fun m => if m = i then ρ i else s * ρ m,
    fun l => if l = i then a else b, Finset.univ.filter fun l => l < E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    show 0 < if l = i then 1 else s * t l
    split
    · exact one_pos
    · exact mul_pos hs (ht l)
  · intro m
    show (if m = i then ρ i else s * ρ m) ≠ 0
    split
    · exact hρ i
    · exact mul_ne_zero hs.ne' (hρ m)
  · ext l m
    have g := congrFun (congrFun hTF l) m
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g ⊢
    by_cases hF : F l m = 0
    · rw [hF, mul_zero] at g
      have g2 := (mul_eq_zero.1 g.symm).resolve_right (Complex.ofReal_ne_zero.2 (hρ m))
      rw [hF, g2, mul_zero, zero_mul]
    · have h1 := hsupp l m hF
      by_cases hl : l = i
      · have hm := h1.1 hl
        subst hl
        subst hm
        rw [ti] at g
        simpa using g
      · have hm : m ≠ i := fun h => hl (h1.2 h)
        simp only [if_neg hl, if_neg hm]
        push_cast
        linear_combination (s : ℂ) * g
  · intro l
    show 0 ≤ (if l = i then a else b) ∧ (if l = i then a else b) ≤ 1 ∧
      Real.sqrt (1 - (if l = i then a else b) ^ 2) ≤ _
    split
    · exact ⟨ha0, ha1, hsig a haE⟩
    · exact ⟨hb0, hb1, hsig b hbE⟩
  · intro l l' m h1 h2
    have h3 : l = i ↔ l' = i := (hsupp l m h1).trans (hsupp l' m h2).symm
    show (if l = i then a else b) = if l' = i then a else b
    simp only [h3]
  · have h : ∀ E : Fin 3, (Finset.univ.filter fun l => l < E).card ≤ (E : ℕ) := by decide
    have h2 := h E
    rw [hE] at h2 ⊢
    exact h2
  · intro l hl
    have hl2 : E ≤ l := by
      by_contra h
      exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, not_le.1 h⟩)
    show 2 * c l * (if l = i then 1 else s * t l) =
      (if l = i then a else b) * (1 + (if l = i then 1 else s * t l) ^ 2)
    rcases ml_cases3 hij hik hjk.ne l with rfl | rfl | rfl
    · rw [if_pos rfl, if_pos rfl]; exact ha hl2
    · rw [if_neg hij.symm, if_neg hij.symm, tj]; exact hbj hl2
    · rw [if_neg hik.symm, if_neg hik.symm, tk]; exact hbk hl2

/-! ## 4. The frames -/

/-- Columns `e_i`, `x`, `y` at positions `i`, `j`, and the third one. -/
def mlFr (i j : Fin 3) (x y : Fin 3 → ℂ) : LkM 3 3 :=
  Matrix.of fun a m => if m = i then (if a = i then 1 else 0) else if m = j then x a else y a

theorem ml_diag_form (H F : LkM 3 3) (m : Fin 3) :
    ((Fᴴ * H * F) m m).re = lkR (fun a => F a m) (H *ᵥ fun a => F a m) := by
  rw [Matrix.mul_assoc]
  rfl

theorem ml_single_form (H : LkM 3 3) (i : Fin 3) :
    lkR (fun a => if a = i then (1 : ℂ) else 0) (H *ᵥ fun a => if a = i then (1 : ℂ) else 0) =
      (H i i).re := by
  rw [lkR_sum, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro b _ hb; simp [hb]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem ml_fr_orth {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3 → Bool)
    (hp : p j ≠ p k) (x y : Fin 3 → ℂ) (hx : x i = 0) (hy : y i = 0) (hx1 : lkN x = 1)
    (hy1 : lkN y = 1) : MlOrth p (mlFr i j x y) := by
  have hself : ∀ z : Fin 3 → ℂ, lkN z = 1 → ∑ a, star (z a) * z a = 1 := by
    intro z hz
    have h4 : ∑ a, star (z a) * z a = ((∑ l, ‖z l‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun l _ => sp_star_mul (z l)
    have h5 : (∑ l, ‖z l‖ ^ 2 : ℝ) = 1 := by
      rw [← sp_norm_dot]
      exact hz
    rw [h4, h5, Complex.ofReal_one]
  have hent : ∀ l m, ((mlFr i j x y)ᴴ * mlFr i j x y) l m =
      ∑ a, star (mlFr i j x y a l) * mlFr i j x y a m := fun l m => rfl
  intro l m hlm
  rw [hent]
  rcases ml_cases3 hij hik hjk l with rfl | rfl | rfl <;>
    rcases ml_cases3 hij hik hjk m with rfl | rfl | rfl
  · simp [mlFr]
  · simp [mlFr, hij, hij.symm, hx]
  · simp [mlFr, hik, hik.symm, hjk.symm, hy]
  · simp [mlFr, hij, hij.symm, hx]
  · simpa [mlFr, hij.symm] using hself x hx1
  · exact absurd hlm hp
  · simp [mlFr, hik, hik.symm, hjk.symm, hy]
  · exact absurd hlm.symm hp
  · simpa [mlFr, hik.symm, hjk.symm] using hself y hy1

/-- The two estimates in a decoupled plane, `c 0 > 0`. -/
theorem ml_dec_core {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j < k) (η ζ : Fin 3 → ℝ)
    (v w v' w' : Fin 3 → ℂ) (hH : MlTwo _ hXA i j k η v w) (hK : MlTwo _ hYA i j k ζ v' w') :
    |η i - ζ i| + (η j - ζ j) - (η k - ζ k) ≤
        ∑ l ∈ Finset.range 3, spread A hA (l + 1) * lkTau c l ∧
      |η i - ζ i| + |(η j - ζ j) + (η k - ζ k)| ≤
        ∑ l ∈ Finset.range 3, spread A hA (l + 1) * lkTau c l := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨-, ei, vi, wi, v1, w1, vH, wH, -, tr⟩ := hH
  obtain ⟨-, ei', -, -, -, -, -, -, ray', tr'⟩ := hK
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : ℝ, 0 < τ ∧ 2 * c k * τ = c j * (1 + τ ^ 2) := by
    have hcj : 0 < c j := h0.trans_le (hc (Fin.zero_le j))
    obtain ⟨t, -, ht1, hct⟩ := lk_mult ![c j, c k, c k] (by
      intro a b hab
      have := hc hjk.le
      fin_cases a <;> fin_cases b <;> simp_all) hcj
    exact ⟨t 1, zero_lt_one.trans_le (ht1 1), hct 1⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 → ℝ, t = fun l => if l = k then τ else 1 := ⟨_, rfl⟩
  have ti : t i = 1 := by rw [ht]; exact if_neg hik
  have tj : t j = 1 := by rw [ht]; exact if_neg hjk.ne
  have tk : t k = τ := by rw [ht]; exact if_pos rfl
  have tpos : ∀ l, 0 < t l := by
    intro l
    rw [ht]
    show 0 < if l = k then τ else 1
    split
    · exact hτ
    · exact one_pos
  have hsgn : ∀ x : ℝ, (if decide (0 ≤ x) then (1 : ℝ) else -1) * x = |x| := by
    intro x
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]; simp [h]
    · rw [abs_of_neg (not_le.1 h)]; simp [h]
  have hanti := lkTau_antitone c hc hc0 hc1
  constructor
  · -- opposite signs
    obtain ⟨m1, x', hm1, hx', ex'⟩ := lk_unit _ (lk_diag_ne tpos v v1)
    obtain ⟨m2, y', hm2, hy', ey'⟩ := lk_unit _ (lk_diag_ne tpos w w1)
    have ex : ∀ a, (t a : ℂ) * v a = (m1 : ℂ) * x' a := fun a => by
      have h := congrFun ex' a
      rw [mulVec_diagonal] at h
      exact h
    have ey : ∀ a, (t a : ℂ) * w a = (m2 : ℂ) * y' a := fun a => by
      have h := congrFun ey' a
      rw [mulVec_diagonal] at h
      exact h
    have xi' : x' i = 0 := by
      have h := ex i
      rw [vi, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Complex.ofReal_ne_zero.2 hm1.ne')
    have yi' : y' i = 0 := by
      have h := ey i
      rw [wi, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Complex.ofReal_ne_zero.2 hm2.ne')
    obtain ⟨p, hp⟩ : ∃ p : Fin 3 → Bool, p = fun l =>
      if l = i then decide (0 ≤ η i - ζ i) else if l = j then true else false := ⟨_, rfl⟩
    have pi : p i = decide (0 ≤ η i - ζ i) := by rw [hp]; exact if_pos rfl
    have pj : p j = true := by rw [hp]; simp [hij.symm]
    have pk : p k = false := by rw [hp]; simp [hik.symm, hjk.ne']
    have hpjk : p j ≠ p k := by rw [pj, pk]; decide
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 3 → ℝ, ρ = fun l => if l = i then 1 else if l = j then m1 else m2 :=
      ⟨_, rfl⟩
    have hρ0 : ∀ l, ρ l ≠ 0 := by
      intro l
      rw [hρ]
      show (if l = i then (1 : ℝ) else if l = j then m1 else m2) ≠ 0
      split
      · exact one_ne_zero
      · split
        · exact hm1.ne'
        · exact hm2.ne'
    have hTF : lkD t * mlFr i j v w = mlFr i j x' y' * lkD ρ := by
      ext a m
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hρ]
      by_cases hm : m = i
      · subst hm
        by_cases ha : a = m
        · subst ha; simp [mlFr, ti]
        · simp [mlFr, ha]
      · by_cases hm' : m = j
        · subst hm'
          simp only [mlFr, Matrix.of_apply, if_neg hm, if_true]
          rw [ex a]; ring
        · simp only [mlFr, Matrix.of_apply, if_neg hm, if_neg hm']
          rw [ey a]; ring
    have hsupp : ∀ l m, mlFr i j v w l m ≠ 0 → (l = i ↔ m = i) := by
      intro l m h
      by_cases hm : m = i
      · subst hm
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        by_contra hl
        exact h (by simp [mlFr, hl])
      · refine ⟨fun hl => ?_, fun h => absurd h hm⟩
        subst hl
        refine absurd ?_ h
        simp only [mlFr, Matrix.of_apply, if_neg hm]
        split
        · exact vi
        · exact wi
    have hkey := ml_key hd A hA X Y hX hY c hc0 hXY p (mlFr i j v w) (mlFr i j x' y')
      (ml_fr_orth hij hik hjk.ne p hpjk v w vi wi v1 w1)
      (ml_fr_orth hij hik hjk.ne p hpjk x' y' xi' yi' hx' hy') (lkTau c) hanti (lkTau_nonneg c)
      (ml_dec_level c hc hc0 hc1 hij hik hjk τ hτ hτc t ti tj tk _ _ ρ hρ0 hTF hsupp)
    rw [ml_sum3 hij hik hjk.ne] at hkey
    simp only [ml_diag_form] at hkey
    have ci : ∀ x y : Fin 3 → ℂ, (fun a => mlFr i j x y a i) = fun a => if a = i then 1 else 0 :=
      fun x y => by funext a; simp [mlFr]
    have cj : ∀ x y : Fin 3 → ℂ, (fun a => mlFr i j x y a j) = x :=
      fun x y => by funext a; simp [mlFr, hij.symm]
    have ck : ∀ x y : Fin 3 → ℂ, (fun a => mlFr i j x y a k) = y :=
      fun x y => by funext a; simp [mlFr, hik.symm, hjk.ne']
    rw [ci, ci, cj, cj, ck, ck, ml_single_form, ml_single_form, ← ei, ← ei', pi, pj, pk, hsgn, vH,
      wH, if_pos rfl, if_neg Bool.false_ne_true] at hkey
    have r1 := (ray' x' xi' hx').2
    have r2 := (ray' y' yi' hy').1
    linarith
  · -- equal signs
    obtain ⟨p, hp⟩ : ∃ p : Fin 3 → Bool, p = fun l =>
      if l = i then decide (0 ≤ η i - ζ i) else decide (0 ≤ (η j - ζ j) + (η k - ζ k)) := ⟨_, rfl⟩
    have pi : p i = decide (0 ≤ η i - ζ i) := by rw [hp]; exact if_pos rfl
    have pj : p j = decide (0 ≤ (η j - ζ j) + (η k - ζ k)) := by rw [hp]; exact if_neg hij.symm
    have pk : p k = decide (0 ≤ (η j - ζ j) + (η k - ζ k)) := by rw [hp]; exact if_neg hik.symm
    have ho : MlOrth p 1 := by
      intro l m _
      rw [Matrix.mul_one, conjTranspose_one, Matrix.one_apply]
    have hkey := ml_key hd A hA X Y hX hY c hc0 hXY p 1 1 ho ho (lkTau c) hanti (lkTau_nonneg c)
      (ml_dec_level c hc hc0 hc1 hij hik hjk τ hτ hτc t ti tj tk 1 1 t (fun l => (tpos l).ne')
        (by rw [Matrix.mul_one, Matrix.one_mul]) (fun l m h => by
          have h2 : l = m := by
            by_contra h3
            exact h (Matrix.one_apply_ne h3)
          rw [h2]))
    rw [ml_sum3 hij hik hjk.ne, conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, pi, pj, pk, ← ei, ← ei', hsgn] at hkey
    have h3 := hsgn ((η j - ζ j) + (η k - ζ k))
    generalize (if decide (0 ≤ (η j - ζ j) + (η k - ζ k)) then (1 : ℝ) else -1) = q at h3 hkey
    rw [← h3]
    have h4 : q * (η j - ζ j + (η k - ζ k)) = q * (((Xᴴ * A * X) j j).re - ((Yᴴ * A * Y) j j).re) +
        q * (((Xᴴ * A * X) k k).re - ((Yᴴ * A * Y) k k).re) := by
      linear_combination q * tr' - q * tr
    linarith

theorem ml_total_swap {d : ℕ} (A : LkM d d) (X Y : LkM d 3)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA = total A Y X hYA hXA :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- **Step 12** for `c 0 > 0`. -/
theorem ml_dec_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (i : Fin 3) (hH : ∀ l, l ≠ i → (Xᴴ * A * X) i l = 0) (hK : ∀ l, l ≠ i → (Yᴴ * A * Y) i l = 0) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j < k := by
    clear hH hK
    revert i
    decide
  obtain ⟨η, v, w, h1⟩ := ml_two _ hXA hij hik hjk.ne hH
  obtain ⟨ζ, v', w', h2⟩ := ml_two _ hYA hij hik hjk.ne hK
  obtain ⟨b1, b2⟩ := ml_dec_core hd A hA X Y hX hY c hc h0 hXY hXA hYA hij hik hjk η ζ v w v' w' h1 h2
  obtain ⟨b3, -⟩ := ml_dec_core hd A hA Y X hY hX c hc h0 (lk_cos_symm X Y c hXY) hYA hXA hij hik
    hjk ζ η v' w' v w h2 h1
  obtain ⟨σ, hσ⟩ := h1.1
  obtain ⟨π, hπ⟩ := h2.1
  have hanti : ∀ (Z : LkM d 3) (hZ : (Zᴴ * A * Z).IsHermitian),
      Antitone fun l : Fin 3 => (eigs _ hZ).getD (l : ℕ) 0 := fun Z hZ a b hab =>
    sp_getD_antitone _ hZ a b hab b.2
  have h3 := ml_perm _ _ (hanti X hXA) (hanti Y hYA) (σ.trans π.symm)
  have h4 : ∑ l : Fin 3, |(eigs _ hXA).getD (l : ℕ) 0 -
      (eigs _ hYA).getD (((σ.trans π.symm) l : Fin 3) : ℕ) 0| = ∑ m, |η m - ζ m| := by
    rw [← Equiv.sum_comp σ fun m => |η m - ζ m|]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hσ, hπ, Equiv.trans_apply, Equiv.apply_symm_apply]
  have h5 : total A X Y hXA hYA ≤ ∑ m, |η m - ζ m| := by
    rw [← h4]
    exact h3
  refine h5.trans ?_
  rw [ml_sum3 hij hik hjk.ne]
  rw [abs_sub_comm (ζ i)] at b3
  rcases abs_cases (η j - ζ j) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (η k - ζ k) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2]
  · linarith [le_abs_self ((η j - ζ j) + (η k - ζ k))]
  · linarith
  · linarith
  · linarith [neg_abs_le ((η j - ζ j) + (η k - ζ k))]

/-- **Step 12.** -/
theorem ml_dec {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (i : Fin 3) (h : ∀ l, l ≠ i → (Xᴴ * A * X) i l = 0 ∧ (Yᴴ * A * Y) i l = 0 ∧
      (Yᴴ * A * X) i l = 0 ∧ (Yᴴ * A * X) l i = 0) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  refine ml_lim A hA X Y hX hY c hc hc0 hXY hXA hYA _ fun e c' hH h1 g2 h3 h4 h5 _ => ?_
  refine (ml_dec_pos hd A hA X _ hX h1 c' h3 h4 g2 hXA hH i (fun l hl => (h l hl).1) ?_).trans ?_
  · intro l hl
    obtain ⟨a1, a2, a3, a4⟩ := h l hl
    have a5 : (Xᴴ * A * Y) i l = 0 := by
      have h6 : Xᴴ * A * Y = (Yᴴ * A * X)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
          Matrix.mul_assoc]
      rw [h6, conjTranspose_apply, a4, star_zero]
    unfold lkTilt
    rw [conjTranspose_mul, lkD_star, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul,
      ← Matrix.mul_assoc A, ← Matrix.mul_assoc _ (A * _), Matrix.mul_diagonal]
    have h7 : ((Y + ((|e| : ℝ) : ℂ) • X)ᴴ * (A * (Y + ((|e| : ℝ) : ℂ) • X))) i l = 0 := by
      have h8 : star ((|e| : ℝ) : ℂ) = ((|e| : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [conjTranspose_add, conjTranspose_smul, h8, ← Matrix.mul_assoc, Matrix.add_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, a1, a2, a3,
        a5, smul_zero, add_zero]
    rw [h7, zero_mul, mul_zero]
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 j) (sp_spread_nonneg A hA _)

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.MultipliersC

section -- RitzK3.MultipliersD

/-
LINK 3, part D. First-order tools: derivatives along sequences, Cayley curves, and difference
quotients of ordered eigenvalues along a subsequence. No spectral gap is used.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix Filter Topology
open scoped ComplexOrder

/-! ## 1. First-order expansions along a sequence -/

/-- `f m = f0 + t m • D m` with `D m → f1`. -/
def MlD (t : ℕ → ℝ) {a b : ℕ} (f : ℕ → LkM a b) (f0 f1 : LkM a b) : Prop :=
  ∃ D : ℕ → LkM a b, (∀ m, f m = f0 + (t m : ℂ) • D m) ∧ Tendsto D atTop (𝓝 f1)

variable {t : ℕ → ℝ}

theorem MlD.const {a b : ℕ} (P : LkM a b) : MlD t (fun _ => P) P 0 :=
  ⟨fun _ => 0, fun _ => by rw [smul_zero, add_zero], tendsto_const_nhds⟩

theorem ml_ofReal_lim (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun m => (t m : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp ht0
  rw [Complex.ofReal_zero] at h
  exact h

theorem ml_ent {a b : ℕ} {f : ℕ → LkM a b} {F : LkM a b} (hf : Tendsto f atTop (𝓝 F))
    (i : Fin a) (j : Fin b) : Tendsto (fun m => f m i j) atTop (𝓝 (F i j)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf i) j

theorem ml_tmul {a b c : ℕ} {f : ℕ → LkM a b} {g : ℕ → LkM b c} {F : LkM a b} {G : LkM b c}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun m => f m * g m) atTop (𝓝 (F * G)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun l _ => (ml_ent hf i l).mul (ml_ent hg l j)

theorem MlD.mul (ht0 : Tendsto t atTop (𝓝 0)) {a b c : ℕ} {f : ℕ → LkM a b} {g : ℕ → LkM b c}
    {f0 f1 : LkM a b} {g0 g1 : LkM b c} (hf : MlD t f f0 f1) (hg : MlD t g g0 g1) :
    MlD t (fun m => f m * g m) (f0 * g0) (f1 * g0 + f0 * g1) := by
  obtain ⟨D, hD, hDl⟩ := hf
  obtain ⟨E, hE, hEl⟩ := hg
  refine ⟨fun m => D m * g0 + f0 * E m + (t m : ℂ) • (D m * E m), fun m => ?_, ?_⟩
  · show f m * g m = _
    rw [hD, hE, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_add]
    abel
  · have h1 := ml_tmul hDl (tendsto_const_nhds (x := g0))
    have h2 := ml_tmul (tendsto_const_nhds (x := f0)) hEl
    have h3 := ml_tmul hDl hEl
    have h4 := (h1.add h2).add ((ml_ofReal_lim ht0).smul h3)
    rw [zero_smul, add_zero] at h4
    exact h4

theorem MlD.star {a b : ℕ} {f : ℕ → LkM a b} {f0 f1 : LkM a b} (hf : MlD t f f0 f1) :
    MlD t (fun m => (f m)ᴴ) f0ᴴ f1ᴴ := by
  obtain ⟨D, hD, hDl⟩ := hf
  refine ⟨fun m => (D m)ᴴ, fun m => ?_, ((continuous_id.matrix_conjTranspose).tendsto f1).comp hDl⟩
  have h : Star.star (t m : ℂ) = (t m : ℂ) := Complex.conj_ofReal _
  show (f m)ᴴ = _
  rw [hD, conjTranspose_add, conjTranspose_smul, h]

theorem MlD.comp {a b : ℕ} {f : ℕ → LkM a b} {f0 f1 : LkM a b} (hf : MlD t f f0 f1) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : MlD (fun m => t (φ m)) (fun m => f (φ m)) f0 f1 := by
  obtain ⟨D, hD, hDl⟩ := hf
  exact ⟨fun m => D (φ m), fun m => hD (φ m), hDl.comp hφ.tendsto_atTop⟩

theorem MlD.lim (ht0 : Tendsto t atTop (𝓝 0)) {a b : ℕ} {f : ℕ → LkM a b} {f0 f1 : LkM a b}
    (hf : MlD t f f0 f1) : Tendsto f atTop (𝓝 f0) := by
  obtain ⟨D, hD, hDl⟩ := hf
  have h := (tendsto_const_nhds (x := f0)).add ((ml_ofReal_lim ht0).smul hDl)
  rw [zero_smul, add_zero] at h
  exact h.congr fun m => (hD m).symm

/-! ## 2. Cayley curves -/

theorem ml_skew_form {n : ℕ} (W : LkM n n) (hW : Wᴴ = -W) (v : Fin n → ℂ) :
    lkR v (W *ᵥ v) = 0 := by
  have h := lkR_mulVec W v v
  rw [hW, neg_mulVec, lkR_comm (-(W *ᵥ v)), lkR_neg] at h
  linarith

theorem ml_skew_unit {n : ℕ} (W : LkM n n) (hW : Wᴴ = -W) : IsUnit (1 - W).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  rw [sub_mulVec, one_mulVec] at h1
  have h2 : lkN v = 0 := by
    have h3 := ml_skew_form W hW v
    rw [← sub_eq_zero.1 h1] at h3
    exact h3
  exact hv (lkN_eq_zero v h2.le)

/-- A unitary curve with given skew-Hermitian velocity. -/
theorem ml_cayley {n : ℕ} (S : LkM n n) (hS : Sᴴ = -S) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ Q : ℕ → LkM n n, (∀ m, (Q m)ᴴ * Q m = 1) ∧ MlD t Q 1 S := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → LkM n n, ∀ m, W m = ((t m / 2 : ℝ) : ℂ) • S := ⟨_, fun m => rfl⟩
  have hWs : ∀ m, (W m)ᴴ = -W m := by
    intro m
    have h : Star.star ((t m / 2 : ℝ) : ℂ) = ((t m / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hW, conjTranspose_smul, h, hS, smul_neg]
  have hu : ∀ m, IsUnit (1 - W m).det := fun m => ml_skew_unit _ (hWs m)
  have hu' : ∀ m, IsUnit (1 + W m).det := fun m => by
    have h := ml_skew_unit (-W m) (by rw [conjTranspose_neg, hWs])
    rwa [sub_neg_eq_add] at h
  refine ⟨fun m => (1 - W m)⁻¹ * (1 + W m), fun m => ?_, fun m => (1 - W m)⁻¹ * S, fun m => ?_, ?_⟩
  · have h1 : ((1 - W m)⁻¹ * (1 + W m))ᴴ = (1 - W m) * (1 + W m)⁻¹ := by
      rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_sub,
        conjTranspose_one, hWs, sub_neg_eq_add, ← sub_eq_add_neg]
    have h2 : (1 + W m) * (1 - W m) = (1 - W m) * (1 + W m) := by noncomm_ring
    have h3 : (1 + W m)⁻¹ * (1 - W m)⁻¹ = (1 - W m)⁻¹ * (1 + W m)⁻¹ := by
      rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, h2]
    show ((1 - W m)⁻¹ * (1 + W m))ᴴ * ((1 - W m)⁻¹ * (1 + W m)) = 1
    rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + W m)⁻¹, h3, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (hu' m), Matrix.mul_one, Matrix.mul_nonsing_inv _ (hu m)]
  · have h1 : (1 + W m) = (1 - W m) + (t m : ℂ) • S := by
      have h2 : (t m : ℂ) • S = W m + W m := by
        rw [hW, ← add_smul, ← Complex.ofReal_add, add_halves]
      rw [h2]
      abel
    show (1 - W m)⁻¹ * (1 + W m) = 1 + (t m : ℂ) • ((1 - W m)⁻¹ * S)
    rw [h1, Matrix.mul_add, Matrix.nonsing_inv_mul _ (hu m), Matrix.mul_smul]
  · have h1 : Tendsto (fun m => 1 - W m) atTop (𝓝 (1 : LkM n n)) := by
      have h2 := ml_ofReal_lim (t := fun m => t m / 2) (by simpa using ht0.div_const 2)
      have h3 := (tendsto_const_nhds (x := (1 : LkM n n))).sub (h2.smul_const S)
      rw [zero_smul, sub_zero] at h3
      exact h3.congr fun m => by rw [hW]
    have h2 : Tendsto (fun m => (1 - W m)⁻¹) atTop (𝓝 (1 : LkM n n)) := by
      have h3 := ((continuous_id.matrix_det).tendsto (1 : LkM n n)).comp h1
      have h4 := ((continuous_id.matrix_adjugate).tendsto (1 : LkM n n)).comp h1
      have h5 : (id (1 : LkM n n)).det ≠ 0 := by
        rw [id, Matrix.det_one]
        exact one_ne_zero
      have h6 := (h3.inv₀ h5).smul h4
      simp only [id, Matrix.det_one, Matrix.adjugate_one, inv_one, one_smul] at h6
      refine h6.congr fun m => ?_
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    have h3 := ((continuous_id.matrix_mul (continuous_const (y := S))).tendsto (1 : LkM n n)).comp h2
    rw [id, Matrix.one_mul] at h3
    exact h3

/-! ## 3. Compactness of frames and eigenvalue quotients -/

theorem ml_norm_le {n : ℕ} (U : LkM n n) (h : ∀ v, lkN (U *ᵥ v) ≤ lkN v) (i j : Fin n) :
    ‖U i j‖ ≤ 1 := by
  have h1 := h (Pi.single j 1)
  have h2 : lkN (Pi.single j (1 : ℂ)) = 1 := by
    rw [lkN_sum, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · exact fun h => absurd (Finset.mem_univ j) h
  have h3 : lkN (U *ᵥ Pi.single j 1) = ∑ l, ‖U l j‖ ^ 2 := by
    rw [mulVec_single_one]
    exact sp_norm_dot _
  rw [h2, h3] at h1
  have h4 := Finset.single_le_sum (f := fun l => ‖U l j‖ ^ 2) (fun l _ => sq_nonneg _)
    (Finset.mem_univ i)
  have h5 : ‖U i j‖ ^ 2 ≤ 1 := h4.trans h1
  nlinarith [norm_nonneg (U i j)]

theorem ml_compact {n : ℕ} (s : Set (LkM n n)) (hs : IsClosed s)
    (hb : ∀ U ∈ s, ∀ i j, ‖U i j‖ ≤ 1) : IsCompact s := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact IsCompact.of_isClosed_subset (X := LkM n n) h1 hs fun U hU i _ j _ =>
    mem_closedBall_zero_iff.2 (hb U hU i j)

/-- **Difference quotients of ordered eigenvalues.** -/
theorem ml_quot {n : ℕ} (B0 B1 : LkM n n) (hB0 : B0.IsHermitian) (B : ℕ → LkM n n)
    (hB : ∀ m, (B m).IsHermitian) (htp : ∀ m, 0 < t m) (ht0 : Tendsto t atTop (𝓝 0))
    (hD : MlD t B B0 B1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : LkM n n, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      B0 = U * lkD (fun i : Fin n => (eigs B0 hB0).getD (i : ℕ) 0) * Uᴴ ∧
      ∀ i : Fin n, Tendsto (fun m => ((eigs _ (hB (φ m))).getD (i : ℕ) 0 -
        (eigs B0 hB0).getD (i : ℕ) 0) / t (φ m)) atTop (𝓝 ((Uᴴ * B1 * U) i i).re) := by
  obtain ⟨l0, hl0⟩ : ∃ l0 : Fin n → ℝ, l0 = fun i : Fin n => (eigs B0 hB0).getD (i : ℕ) 0 :=
    ⟨_, rfl⟩
  choose W lam _ hlam hW1 hW2 hWd using fun m => sp_diag (B m) (hB m)
  have hcomp : IsCompact {U : LkM n n | Uᴴ * U = 1} := by
    refine ml_compact _ (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const) fun U hU => ml_norm_le U fun v => (lk_iso U hU v).le
  haveI : FirstCountableTopology (LkM n n) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  obtain ⟨U, hU, φ, hφ, hUl⟩ := hcomp.tendsto_subseq hW1
  have hU1 : Uᴴ * U = 1 := hU
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.1 hU1
  have hD' := hD.comp hφ
  have ht0' : Tendsto (fun m => t (φ m)) atTop (𝓝 0) := ht0.comp hφ.tendsto_atTop
  have hBl : Tendsto (fun m => B (φ m)) atTop (𝓝 B0) := hD'.lim ht0'
  -- ordered eigenvalues converge
  have hll : ∀ i, Tendsto (fun m => lam (φ m) i) atTop (𝓝 (l0 i)) := by
    intro i
    have hg : Continuous fun Z : LkM n n => ∑ a, ∑ b, ‖(Z - B0) a b‖ :=
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        ((continuous_id.sub continuous_const).matrix_elem a b).norm
    have hlim := (hg.tendsto B0).comp hBl
    have hz : ∑ a, ∑ b, ‖(B0 - B0) a b‖ = 0 := by
      simp only [sub_self, Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
    rw [hz] at hlim
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun y => dist_nonneg) (fun m => ?_) hlim)
    rw [Real.dist_eq, ← hlam, hl0]
    exact weyl_proved _ _ (hB (φ m)) hB0 _ (fun v => lk_entry_bound _ v) i i.2
  have hdl : Tendsto (fun m => lkD (lam (φ m))) atTop (𝓝 (lkD l0)) := by
    have h1 : Continuous fun x : Fin n → ℝ => lkD x :=
      Continuous.matrix_diagonal (continuous_pi fun i =>
        Complex.continuous_ofReal.comp (continuous_apply i))
    exact (h1.tendsto l0).comp (tendsto_pi_nhds.2 hll)
  have hrel : ∀ m, B m * W m = W m * lkD (lam m) := by
    intro m
    have h1 : W m * lkD (lam m) * (W m)ᴴ * W m = W m * lkD (lam m) := by
      rw [Matrix.mul_assoc, hW1, Matrix.mul_one]
    rw [← hWd m] at h1
    exact h1
  have h0U : B0 * U = U * lkD l0 := by
    have h1 := ml_tmul hBl hUl
    have h2 := ml_tmul hUl hdl
    exact tendsto_nhds_unique h1 (h2.congr fun m => (hrel (φ m)).symm)
  have hd0 : B0 = U * lkD l0 * Uᴴ := by
    rw [← h0U, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have hUs : Uᴴ * B0 = lkD l0 * Uᴴ := by
    conv_lhs => rw [hd0]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  refine ⟨φ, hφ, U, hU1, hU2, by rw [← hl0]; exact hd0, fun i => ?_⟩
  obtain ⟨D, hDe0, hDl⟩ := hD'
  have hDe : ∀ m, B (φ m) = B0 + (t (φ m) : ℂ) • D m := hDe0
  -- the exact identity
  have hid : ∀ m, (Uᴴ * W (φ m)) i i * ((lam (φ m) i : ℂ) - (l0 i : ℂ)) =
      (t (φ m) : ℂ) * (Uᴴ * D m * W (φ m)) i i := by
    intro m
    have h1 : Uᴴ * (B (φ m) * W (φ m)) = Uᴴ * W (φ m) * lkD (lam (φ m)) := by
      rw [hrel, ← Matrix.mul_assoc]
    have h2 : Uᴴ * (B (φ m) * W (φ m)) =
        lkD l0 * (Uᴴ * W (φ m)) + (t (φ m) : ℂ) • (Uᴴ * D m * W (φ m)) := by
      rw [hDe m, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hUs, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc (lkD l0)]
    have h3 := congrFun (congrFun (h1.symm.trans h2) i) i
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul] at h3
    linear_combination h3
  have l1 : Tendsto (fun m => (Uᴴ * W (φ m)) i i) atTop (𝓝 1) := by
    have h1 := ml_ent (ml_tmul (tendsto_const_nhds (x := Uᴴ)) hUl) i i
    rw [hU1, Matrix.one_apply_eq] at h1
    exact h1
  have l2 : Tendsto (fun m => (Uᴴ * D m * W (φ m)) i i) atTop (𝓝 ((Uᴴ * B1 * U) i i)) :=
    ml_ent (ml_tmul (ml_tmul (tendsto_const_nhds (x := Uᴴ)) hDl) hUl) i i
  have l3 := (Complex.continuous_re.tendsto _).comp (l2.div l1 one_ne_zero)
  rw [div_one] at l3
  refine l3.congr' ?_
  filter_upwards [l1.eventually_ne one_ne_zero] with m hm
  have h1 := hid m
  have h2 : ((t (φ m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (htp _).ne'
  have h3 : (Uᴴ * D m * W (φ m)) i i / (Uᴴ * W (φ m)) i i =
      (((lam (φ m) i - l0 i) / t (φ m) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, div_eq_div_iff hm h2]
    linear_combination -h1
  show ((Uᴴ * D m * W (φ m)) i i / (Uᴴ * W (φ m)) i i).re = _
  rw [h3, Complex.ofReal_re, hlam, hl0]

/-- Quotients of square roots. -/
theorem ml_sqrt_quot {a : ℕ → ℝ} {a0 q : ℝ} (h0 : 0 < a0) (htp : ∀ m, 0 < t m)
    (ht0 : Tendsto t atTop (𝓝 0)) (h : Tendsto (fun m => (a m - a0) / t m) atTop (𝓝 q)) :
    Tendsto (fun m => (Real.sqrt (a m) - Real.sqrt a0) / t m) atTop
      (𝓝 (q / (2 * Real.sqrt a0))) := by
  have ha : Tendsto a atTop (𝓝 a0) := by
    have h1 := (ht0.mul h).add_const a0
    rw [zero_mul, zero_add] at h1
    refine h1.congr fun m => ?_
    rw [mul_div_cancel₀ _ (htp m).ne', sub_add_cancel]
  have hs := (Real.continuous_sqrt.tendsto a0).comp ha
  have hp := Real.sqrt_pos.2 h0
  have h2 := h.div (hs.add_const (Real.sqrt a0)) (by positivity)
  rw [← two_mul] at h2
  refine h2.congr' ?_
  filter_upwards [ha.eventually (lt_mem_nhds h0)] with m hm
  have e1 := Real.sq_sqrt hm.le
  have e2 := Real.sq_sqrt h0.le
  have hp1 := Real.sqrt_pos.2 hm
  have h3 := (htp m).ne'
  show (a m - a0) / t m / (Real.sqrt (a m) + Real.sqrt a0) = _
  have h4 : Real.sqrt (a m) + Real.sqrt a0 ≠ 0 := by positivity
  rw [div_div, div_eq_div_iff (mul_ne_zero h3 h4) h3]
  linear_combination (-(t m)) * e1 + t m * e2

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.MultipliersD

section -- RitzK3.MultipliersE

/-
LINK 3, part E. The admissible multipliers form a convex compact set, and separation in the
space of pairs of skew-Hermitian matrices gives the two stationarity equations.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix Filter Topology
open scoped ComplexOrder

/-! ## 1. Admissible multipliers -/

/-- Projector on the eigenspace of level `t`. -/
noncomputable def mlP (U : LkM 3 3) (h : Fin 3 → ℝ) (t : ℝ) : LkM 3 3 :=
  U * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Uᴴ

structure MlAdm (H U : LkM 3 3) (h e : Fin 3 → ℝ) (M : LkM 3 3) : Prop where
  herm : Mᴴ = M
  contr : ∀ v, lkN (M *ᵥ v) ≤ lkN v
  comm : M * H = H * M
  tr : ∀ t : ℝ, (M * mlP U h t).trace = ∑ i, if h i = t then (e i : ℂ) else 0
  val : (H * M).trace = ((∑ i, e i * h i : ℝ) : ℂ)

/-- Real combination of complex matrices, written with complex scalars. -/
noncomputable def mlLc {m n : ℕ} (a b : ℝ) (P Q : LkM m n) : LkM m n := (a : ℂ) • P + (b : ℂ) • Q

theorem ml_lc {m n : ℕ} (a b : ℝ) (M N : Fin m → Fin n → ℂ) : a • M + b • N = mlLc a b M N := by
  funext i j
  show a • M i j + b • N i j = (a : ℂ) * M i j + (b : ℂ) * N i j
  rw [Complex.real_smul, Complex.real_smul]

theorem ml_adm_comb (H U : LkM 3 3) (h e : Fin 3 → ℝ) (M N : LkM 3 3) (hM : MlAdm H U h e M)
    (hN : MlAdm H U h e N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    MlAdm H U h e (mlLc a b M N) := by
  have hab' : (a : ℂ) + b = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  have sa : Star.star (a : ℂ) = a := Complex.conj_ofReal _
  have sb : Star.star (b : ℂ) = b := Complex.conj_ofReal _
  unfold mlLc
  refine ⟨?_, fun v => ?_, ?_, fun t => ?_, ?_⟩
  · rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, sa, sb, hM.herm, hN.herm]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, lkN_add, lkN_smul, lkN_smul,
      lkR_smul, lkR_comm, lkR_smul]
    have h1 := lkN_nonneg (N *ᵥ v - M *ᵥ v)
    rw [lkN_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left (hM.contr v) ha
    have h3 := mul_le_mul_of_nonneg_left (hN.contr v) hb
    have h4 := mul_nonneg (mul_nonneg ha hb) h1
    have h5 : b = 1 - a := by linarith
    subst h5
    linarith
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, hM.comm, hN.comm]
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul,
      hM.tr, hN.tr, ← add_smul, hab', one_smul]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      hM.val, hN.val, ← add_smul, hab', one_smul]

theorem ml_adm_convex (H U : LkM 3 3) (h e : Fin 3 → ℝ) :
    Convex ℝ {M : Fin 3 → Fin 3 → ℂ | MlAdm H U h e M} := by
  intro M hM N hN a b ha hb hab
  show MlAdm H U h e (a • M + b • N)
  rw [ml_lc]
  exact ml_adm_comb H U h e M N hM hN a b ha hb hab

theorem ml_adm_compact (H U : LkM 3 3) (h e : Fin 3 → ℝ) :
    IsCompact {M : LkM 3 3 | MlAdm H U h e M} := by
  refine ml_compact _ ?_ fun M hM => ml_norm_le M hM.contr
  have hE : {M : LkM 3 3 | MlAdm H U h e M} = {M | Mᴴ = M} ∩ ((⋂ v, {M | lkN (M *ᵥ v) ≤ lkN v}) ∩
      ({M | M * H = H * M} ∩ ((⋂ t : ℝ, {M | (M * mlP U h t).trace =
        ∑ i, if h i = t then (e i : ℂ) else 0}) ∩
        {M | (H * M).trace = ((∑ i, e i * h i : ℝ) : ℂ)}))) := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [hE]
  have hi : Continuous fun M : LkM 3 3 => M := continuous_id
  refine (isClosed_eq hi.matrix_conjTranspose hi).inter ((isClosed_iInter fun v => ?_).inter
    ((isClosed_eq (hi.matrix_mul continuous_const) (continuous_const.matrix_mul hi)).inter
      ((isClosed_iInter fun t => isClosed_eq (hi.matrix_mul continuous_const).matrix_trace
        continuous_const).inter
        (isClosed_eq (continuous_const.matrix_mul hi).matrix_trace continuous_const))))
  have hv : Continuous fun M : LkM 3 3 => M *ᵥ v := hi.matrix_mulVec continuous_const
  refine isClosed_le ?_ continuous_const
  exact Complex.continuous_re.comp (hv.star.dotProduct hv)

/-- Every diagonalising frame gives an admissible multiplier. -/
theorem ml_adm_mem (H U W : LkM 3 3) (h e : Fin 3 → ℝ) (he : ∀ i, e i * e i = 1)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hHU : H = U * lkD h * Uᴴ) (hHW : H = W * lkD h * Wᴴ) :
    MlAdm H U h e (W * lkD e * Wᴴ) := by
  have cn : ∀ a b : LkM 3 3, W * a * Wᴴ * (W * b * Wᴴ) = W * (a * b) * Wᴴ := by
    intro a b
    calc _ = W * a * (Wᴴ * W) * b * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have tn : ∀ a : LkM 3 3, (W * a * Wᴴ).trace = a.trace := by
    intro a
    rw [trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hs : (W * lkD e * Wᴴ)ᴴ = W * lkD e * Wᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, lkD_star,
      Matrix.mul_assoc]
  refine ⟨hs, fun v => ?_, ?_, fun t => ?_, ?_⟩
  · refine (lk_iso _ ?_ v).le
    rw [hs, cn, lkD_mul, lkD_one _ he, Matrix.mul_one]
    exact mul_eq_one_comm.1 hW
  · rw [hHW, cn, cn, lkD_mul, lkD_mul]
    simp only [mul_comm]
  · -- the projector does not depend on the frame
    have hP : mlP U h t = mlP W h t := by
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = Uᴴ * W := ⟨_, rfl⟩
      have h1 : lkD h * Z = Z * lkD h := by
        have e1 : Uᴴ * H * W = lkD h * Z := by
          rw [hHU, hZ]
          calc _ = (Uᴴ * U) * (lkD h * (Uᴴ * W)) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU, Matrix.one_mul]
        have e2 : Uᴴ * H * W = Z * lkD h := by
          rw [hHW, hZ]
          calc _ = Uᴴ * W * lkD h * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hW, Matrix.mul_one]
        rw [← e1, e2]
      have h2 : Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Z =
          Z * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) := by
        ext i j
        have h3 := congrFun (congrFun h1 i) j
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h3 ⊢
        by_cases hz : Z i j = 0
        · rw [hz, mul_zero, zero_mul]
        · have h4 : (h i : ℂ) = h j := by
            apply mul_right_cancel₀ hz
            rw [h3, mul_comm]
          rw [Complex.ofReal_inj.1 h4, mul_comm]
      have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
      have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
      unfold mlP
      calc _ = U * (Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Z) * Wᴴ := by
            rw [hZ]
            calc _ = U * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Uᴴ *
                  (W * Wᴴ) := by rw [hW2, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = (U * Uᴴ) * W * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Wᴴ := by
            rw [h2, hZ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul]
    rw [hP, mlP, cn, tn, Matrix.diagonal_mul_diagonal, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · rw [hHW, cn, tn, lkD_mul, trace_diagonal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-! ## 2. Traces -/

theorem ml_tr_cyc {a b : ℕ} (M : LkM b b) (P : LkM b a) (B : LkM a a) (Q : LkM a b) :
    (M * (P * B * Q)).trace = (B * (Q * M * P)).trace := by
  calc _ = ((M * P * B) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = ((Q * M * P) * B).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := trace_mul_comm _ _

theorem ml_tr_comm {n : ℕ} (P A S : LkM n n) :
    ((A * S - S * A) * P).trace = (S * (P * A - A * P)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc A S P,
    trace_mul_comm A, Matrix.mul_assoc, Matrix.mul_assoc]

theorem ml_skew_tr {n : ℕ} (G z : LkM n n) (hz : zᴴ = -z) :
    (((1 / 2 : ℂ) • (G - Gᴴ)) * z).trace.re = (G * z).trace.re := by
  have h1 : (Gᴴ * z).trace.re = -(G * z).trace.re := by
    have h2 : (Gᴴ * z)ᴴ = -(z * G) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hz, Matrix.neg_mul]
    have h3 := congrArg (fun Z => (Matrix.trace Z).re) h2
    simp only [trace_conjTranspose, trace_neg, Complex.neg_re, Complex.star_def,
      Complex.conj_re] at h3
    rw [h3, trace_mul_comm z G]
  have h4 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [Matrix.smul_mul, trace_smul, Matrix.sub_mul, trace_sub, h4, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.sub_re, h1]
  ring

theorem ml_skew_half {n : ℕ} (G : LkM n n) :
    ((1 / 2 : ℂ) • (G - Gᴴ))ᴴ = -((1 / 2 : ℂ) • (G - Gᴴ)) := by
  have h4 : Star.star (1 / 2 : ℂ) = 1 / 2 := by
    have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h]
    exact Complex.conj_ofReal _
  rw [conjTranspose_smul, h4, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]

/-- Real functionals on complex matrices are real parts of traces. -/
theorem ml_rep {n : ℕ} (f : (Fin n → Fin n → ℂ) →ₗ[ℝ] ℝ) :
    ∃ G : LkM n n, ∀ z : LkM n n, f z = (G * z).trace.re := by
  refine ⟨Matrix.of fun b a => (f (Pi.single a (Pi.single b 1)) : ℂ) -
    Complex.I * (f (Pi.single a (Pi.single b Complex.I)) : ℂ), fun z => ?_⟩
  have h1 : ∀ (a b : Fin n) (w : ℂ), f (Pi.single a (Pi.single b w)) =
      w.re * f (Pi.single a (Pi.single b 1)) + w.im * f (Pi.single a (Pi.single b Complex.I)) := by
    intro a b w
    have h2 : (Pi.single a (Pi.single b w) : Fin n → Fin n → ℂ) =
        w.re • (Pi.single a (Pi.single b 1) : Fin n → Fin n → ℂ) +
          w.im • (Pi.single a (Pi.single b Complex.I) : Fin n → Fin n → ℂ) := by
      funext i j
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = b
        · subst hj
          simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
          exact (Complex.re_add_im w).symm
        · simp [hj]
      · simp [hi]
    rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h3 : (z : Fin n → Fin n → ℂ) = ∑ a, ∑ b, Pi.single a (Pi.single b (z a b)) := by
    funext i j
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h4 : f z = ∑ a, ∑ b, f (Pi.single a (Pi.single b (z a b))) := by
    conv_lhs => rw [h3]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_sum _ _ _
  rw [h4, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [h1]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

/-! ## 3. Separation -/

/-- The commutator `[Q M Q*, A]`. -/
noncomputable def mlC (A : LkM 6 6) (Q : LkM 6 3) (M : LkM 3 3) : LkM 6 6 :=
  Q * M * Qᴴ * A - A * (Q * M * Qᴴ)

noncomputable def mlW (X Y : LkM 6 3) (d : Fin 3 → ℝ) : LkM 6 6 :=
  (1 / 2 : ℂ) • (Y * lkD d * Xᴴ - (Y * lkD d * Xᴴ)ᴴ)

theorem mlC_skew (A : LkM 6 6) (hA : A.IsHermitian) (Q : LkM 6 3) (M : LkM 3 3) (hM : Mᴴ = M) :
    (mlC A Q M)ᴴ = -mlC A Q M := by
  have h1 : (Q * M * Qᴴ)ᴴ = Q * M * Qᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM, Matrix.mul_assoc]
  unfold mlC
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul A, h1, hA.eq, neg_sub]

theorem mlC_comb (A : LkM 6 6) (Q : LkM 6 3) (M N : LkM 3 3) (a b : ℝ) :
    mlC A Q (mlLc a b M N) = (a : ℂ) • mlC A Q M + (b : ℂ) • mlC A Q N := by
  unfold mlC mlLc
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

theorem mlC_l1 (A W : LkM 6 6) (Q : LkM 6 3) (M N : LkM 3 3) (a b : ℝ) (hab : (a : ℂ) + b = 1) :
    mlC A Q (mlLc a b M N) - W = mlLc a b (mlC A Q M - W) (mlC A Q N - W) := by
  rw [mlC_comb]
  unfold mlLc
  have hW : W = (a : ℂ) • W + (b : ℂ) • W := by rw [← add_smul, hab, one_smul]
  rw [smul_sub, smul_sub]
  conv_lhs => rw [hW]
  abel

theorem mlC_l2 (A W : LkM 6 6) (Q : LkM 6 3) (M N : LkM 3 3) (a b : ℝ) (hab : (a : ℂ) + b = 1) :
    W - mlC A Q (mlLc a b M N) = mlLc a b (W - mlC A Q M) (W - mlC A Q N) := by
  rw [mlC_comb]
  unfold mlLc
  have hW : W = (a : ℂ) • W + (b : ℂ) • W := by rw [← add_smul, hab, one_smul]
  rw [smul_sub, smul_sub]
  conv_lhs => rw [hW]
  abel

theorem ml_csub {α : Type*} [TopologicalSpace α] {m n : ℕ} {f g : α → LkM m n} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => f x - g x :=
  continuous_matrix fun i j => (hf.matrix_elem i j).sub (hg.matrix_elem i j)

theorem mlC_cont (A : LkM 6 6) (Q : LkM 6 3) : Continuous fun M : LkM 3 3 => mlC A Q M := by
  have h : Continuous fun M : LkM 3 3 => Q * M * Qᴴ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact ml_csub (h.matrix_mul continuous_const) (continuous_const.matrix_mul h)

theorem ml_sep (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (d : Fin 3 → ℝ)
    (S1 S2 : Set (Fin 3 → Fin 3 → ℂ)) (c1 : Convex ℝ S1) (c2 : Convex ℝ S2) (k1 : IsCompact S1)
    (k2 : IsCompact S2) (h1 : ∀ M : LkM 3 3, M ∈ S1 → Mᴴ = M) (h2 : ∀ M : LkM 3 3, M ∈ S2 → Mᴴ = M)
    (hdir : ∀ S S' : LkM 6 6, Sᴴ = -S → S'ᴴ = -S' → ∃ M N : LkM 3 3, M ∈ S1 ∧ N ∈ S2 ∧
      (M * (Xᴴ * (A * S - S * A) * X)).trace.re - (N * (Yᴴ * (A * S' - S' * A) * Y)).trace.re +
        (lkD d * (Xᴴ * (S' - S) * Y)).trace.re ≤ 0) :
    ∃ M N : LkM 3 3, M ∈ S1 ∧ N ∈ S2 ∧ mlC A X M = mlW X Y d ∧ mlC A Y N = mlW X Y d := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) →
      (Fin 6 → Fin 6 → ℂ) × (Fin 6 → Fin 6 → ℂ),
      ∀ p, Φ p = (mlC A X p.1 - mlW X Y d, mlW X Y d - mlC A Y p.2) := ⟨_, fun _ => rfl⟩
  have hWs : (mlW X Y d)ᴴ = -mlW X Y d := ml_skew_half _
  have hz : (0 : (Fin 6 → Fin 6 → ℂ) × (Fin 6 → Fin 6 → ℂ)) ∈ Φ '' (S1 ×ˢ S2) := by
    refine zero_mem_of_directional _ ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
      have hab' : (a : ℂ) + b = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
      refine ⟨a • p + b • q, (c1.prod c2) hp hq ha hb hab, ?_⟩
      rw [hΦ, hΦ, hΦ]
      refine Prod.ext ?_ ?_
      · show mlC A X (a • p.1 + b • q.1) - mlW X Y d = _
        rw [ml_lc]
        exact (mlC_l1 A _ X p.1 q.1 a b hab').trans (ml_lc _ _ _ _).symm
      · show mlW X Y d - mlC A Y (a • p.2 + b • q.2) = _
        rw [ml_lc]
        exact (mlC_l2 A _ Y p.2 q.2 a b hab').trans (ml_lc _ _ _ _).symm
    · refine (k1.prod k2).image ?_
      have h : Φ = fun p => (mlC A X p.1 - mlW X Y d, mlW X Y d - mlC A Y p.2) := funext hΦ
      rw [h]
      have a1 : Continuous fun p : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) => mlC A X p.1 :=
        (mlC_cont A X).comp continuous_fst
      have a2 : Continuous fun p : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) => mlC A Y p.2 :=
        (mlC_cont A Y).comp continuous_snd
      exact (ml_csub a1 continuous_const).prodMk (ml_csub continuous_const a2)
    · intro f
      obtain ⟨G1, hG1⟩ := ml_rep (f.toLinearMap ∘ₗ LinearMap.inl ℝ (Fin 6 → Fin 6 → ℂ)
        (Fin 6 → Fin 6 → ℂ))
      obtain ⟨G2, hG2⟩ := ml_rep (f.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin 6 → Fin 6 → ℂ)
        (Fin 6 → Fin 6 → ℂ))
      have hf : ∀ z w : LkM 6 6, f ((z, w) : (Fin 6 → Fin 6 → ℂ) × (Fin 6 → Fin 6 → ℂ)) =
          (G1 * z).trace.re + (G2 * w).trace.re := by
        intro z w
        have h : ∀ z w : Fin 6 → Fin 6 → ℂ, f (z, w) = f (z, 0) + f (0, w) := by
          intro z w
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        exact (h z w).trans (congrArg₂ (· + ·) (hG1 z) (hG2 w))
      obtain ⟨S, hS⟩ : ∃ S, S = (1 / 2 : ℂ) • (G1 - G1ᴴ) := ⟨_, rfl⟩
      obtain ⟨S', hS'⟩ : ∃ S', S' = (1 / 2 : ℂ) • (G2 - G2ᴴ) := ⟨_, rfl⟩
      have sS : Sᴴ = -S := by rw [hS]; exact ml_skew_half _
      have sS' : S'ᴴ = -S' := by rw [hS']; exact ml_skew_half _
      obtain ⟨M, N, hM, hN, hle⟩ := hdir S S' sS sS'
      refine ⟨Φ (M, N), ⟨(M, N), ⟨hM, hN⟩, rfl⟩, ?_⟩
      have w1 := mlC_skew A hA X M (h1 M hM)
      have w2 := mlC_skew A hA Y N (h2 N hN)
      have t1 : (G1 * (mlC A X M - mlW X Y d)).trace.re =
          (S * (mlC A X M - mlW X Y d)).trace.re := by
        rw [hS, ml_skew_tr]
        rw [conjTranspose_sub, w1, hWs]; abel
      have t2 : (G2 * (mlW X Y d - mlC A Y N)).trace.re =
          (S' * (mlW X Y d - mlC A Y N)).trace.re := by
        rw [hS', ml_skew_tr]
        rw [conjTranspose_sub, w2, hWs]; abel
      have t3 : ∀ Z : LkM 6 6, Zᴴ = -Z → (Z * (Y * lkD d * Xᴴ)).trace.re =
          (Z * mlW X Y d).trace.re := by
        intro Z hZ
        rw [trace_mul_comm Z, trace_mul_comm Z, mlW, ml_skew_tr _ _ hZ]
      rw [ml_tr_cyc M Xᴴ _ X, ml_tr_cyc N Yᴴ _ Y, ml_tr_cyc (lkD d) Xᴴ _ Y, ml_tr_comm, ml_tr_comm, Matrix.sub_mul, trace_sub,
        Complex.sub_re, t3 S sS, t3 S' sS'] at hle
      rw [hΦ]
      refine (hf _ _).trans_le ?_
      rw [t1, t2, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re,
        Complex.sub_re]
      unfold mlC
      linarith
  obtain ⟨⟨M, N⟩, ⟨hM, hN⟩, h0⟩ := hz
  rw [hΦ] at h0
  exact ⟨M, N, hM, hN, sub_eq_zero.1 (congrArg Prod.fst h0),
    (sub_eq_zero.1 (congrArg Prod.snd h0)).symm⟩

/-! ## 4. The equations (E) -/

theorem mlW_mid (X Y : LkM 6 3) (d c g : Fin 3 → ℝ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hYX : Yᴴ * X = lkD c) (hg : ∀ l, c l * g l = d l * (1 - c l ^ 2) / 2) :
    Yᴴ * mlW X Y d * X = lkD c * lkD g := by
  have h1 : (Y * lkD d * Xᴴ)ᴴ = X * lkD d * Yᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, lkD_star,
      Matrix.mul_assoc]
  have h2 : Yᴴ * mlW X Y d * X = (1 / 2 : ℂ) • (lkD d - lkD c * lkD d * lkD c) := by
    unfold mlW
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 2
    · calc _ = (Yᴴ * Y) * lkD d * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hX, hY, Matrix.one_mul, Matrix.mul_one]
    · rw [← hYX]; simp only [Matrix.mul_assoc]
  rw [h2, lkD_mul, lkD_mul, lkD_mul]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.sub_apply, lkD_app, lkD_app, lkD_app, hg, smul_eq_mul]
    push_cast
    ring
  · rw [Matrix.smul_apply, Matrix.sub_apply, lkD_ne _ hij, lkD_ne _ hij, lkD_ne _ hij, sub_zero,
      smul_zero]

theorem ml_eqX (A : LkM 6 6) (X Y : LkM 6 3) (M : LkM 3 3) (d c g : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (hYX : Yᴴ * X = lkD c) (hg : ∀ l, c l * g l = d l * (1 - c l ^ 2) / 2)
    (hM : M * (Xᴴ * A * X) = Xᴴ * A * X * M) (h : mlC A X M = mlW X Y d) :
    Yᴴ * A * X * M = lkD c * (Xᴴ * A * X * M - lkD g) := by
  have h1 := mlW_mid X Y d c g hX hY hYX hg
  have h2 : Yᴴ * mlC A X M * X = lkD c * (M * (Xᴴ * A * X)) - Yᴴ * A * X * M := by
    unfold mlC
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hYX]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc _ = Yᴴ * A * X * M * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hX, Matrix.mul_one]
  rw [h, h1, hM] at h2
  rw [Matrix.mul_sub, h2]
  abel

theorem ml_eqY (A : LkM 6 6) (X Y : LkM 6 3) (N : LkM 3 3) (d c g : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (hYX : Yᴴ * X = lkD c) (hg : ∀ l, c l * g l = d l * (1 - c l ^ 2) / 2)
    (hN : N * (Yᴴ * A * Y) = Yᴴ * A * Y * N) (h : mlC A Y N = mlW X Y d) :
    N * (Yᴴ * A * X) = (N * (Yᴴ * A * Y) + lkD g) * lkD c := by
  have h1 := mlW_mid X Y d c g hX hY hYX hg
  have h2 : Yᴴ * mlC A Y N * X = N * (Yᴴ * A * X) - Yᴴ * A * Y * N * lkD c := by
    unfold mlC
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hYX]
    congr 1
    · calc _ = (Yᴴ * Y) * (N * (Yᴴ * A * X)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hY, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  have h3 : lkD c * lkD g = lkD g * lkD c := by
    rw [lkD_mul, lkD_mul]; simp only [mul_comm]
  rw [h, h1, h3, ← hN] at h2
  rw [Matrix.add_mul, h2]
  abel

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.MultipliersE

section -- RitzK3.MultipliersF

/-
LINK 3, part F. First variation of `F - L R` at an extremiser along two independent unitary
curves, and the resulting multipliers.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix Filter Topology
open scoped ComplexOrder

theorem ml_tr_diag {n : ℕ} (e : Fin n → ℝ) (Z : LkM n n) :
    (lkD e * Z).trace.re = ∑ i, e i * (Z i i).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.re_ofReal_mul]

/-- With distinct diagonal entries, a diagonalising frame is a permutation up to phases. -/
theorem ml_simple (a b : Fin 3 → ℝ) (W Z : LkM 3 3) (hW : Wᴴ * W = 1)
    (hinj : ∀ i j, a i = a j → i = j) (hb : ∀ i, b i = a (Fin.rev i))
    (h : lkD a = W * lkD b * Wᴴ) (i : Fin 3) :
    (Wᴴ * Z * W) i i = Z (Fin.rev i) (Fin.rev i) := by
  have h1 : lkD a * W = W * lkD b := by
    rw [h, Matrix.mul_assoc, hW, Matrix.mul_one]
  have h2 : ∀ p, p ≠ Fin.rev i → W p i = 0 := by
    intro p hp
    have h3 := congrFun (congrFun h1 p) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hb] at h3
    by_contra hne
    have h4 : (a p : ℂ) = a (Fin.rev i) := mul_right_cancel₀ hne (by rw [h3, mul_comm])
    exact hp (hinj _ _ (Complex.ofReal_inj.1 h4))
  have h5 : Star.star (W (Fin.rev i) i) * W (Fin.rev i) i = 1 := by
    have h6 := congrFun (congrFun hW i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i), Matrix.one_apply_eq] at h6
    · exact h6
    · intro p _ hp; rw [h2 p hp, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i), Matrix.mul_apply,
    Finset.sum_eq_single (Fin.rev i)]
  · rw [conjTranspose_apply]
    linear_combination Z (Fin.rev i) (Fin.rev i) * h5
  · intro p _ hp; rw [conjTranspose_apply, h2 p hp, star_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro p _ hp; rw [h2 p hp, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Derivative of a sine along a curve of Gram matrices with simple spectrum. -/
theorem ml_sine_quot {t : ℕ → ℝ} (htp : ∀ m, 0 < t m) (ht0 : Tendsto t atTop (𝓝 0))
    (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hinj : ∀ i j, c i = c j → i = j)
    (X Y : LkM 6 3) (hXY : Xᴴ * Y = lkD c) (Xm Ym : ℕ → LkM 6 3) (C1 : LkM 3 3)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hMm : ∀ m, (((Xm m)ᴴ * Ym m)ᴴ * ((Xm m)ᴴ * Ym m)).IsHermitian)
    (hD : MlD t (fun m => (Xm m)ᴴ * Ym m) (Xᴴ * Y) C1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : Fin 3, c j < 1 →
      Tendsto (fun m => ((sines (Xm (φ m)) (Ym (φ m)) (hMm (φ m))).getD (j : ℕ) 0 -
        (sines X Y hM).getD (j : ℕ) 0) / t (φ m)) atTop
        (𝓝 (-(c j * (C1 j j).re) / lkTau c j)) := by
  have hG := MlD.mul ht0 hD.star hD
  obtain ⟨φ, hφ, W, hW, -, hd, hq⟩ := ml_quot _ _ hM _ hMm htp ht0 hG
  refine ⟨φ, hφ, fun j hj => ?_⟩
  have h1 : (Xᴴ * Y)ᴴ * (Xᴴ * Y) = lkD fun i => c i ^ 2 := by
    rw [hXY, lkD_star, lkD_mul]
    exact congrArg lkD (funext fun i => (sq (c i)).symm)
  have h2 : Monotone fun i => c i ^ 2 := fun a b hab => pow_le_pow_left₀ (hc0 a) (hc hab) 2
  have h3 : ∀ i : Fin 3, (eigs _ hM).getD (i : ℕ) 0 = c (Fin.rev i) ^ 2 := fun i => by
    rw [lk_eigs_congr h1 hM (lkD_herm _)]
    exact lk_eigs_diag_mono (fun i => c i ^ 2) h2 (lkD_herm _) i
  have hrev : ((Fin.rev j : Fin 3) : ℕ) = 3 - 1 - (j : ℕ) := by
    rw [Fin.val_rev]; omega
  have hpos : 0 < 1 - c j ^ 2 := by nlinarith [hc0 j]
  have hs := ml_simple (fun i => c i ^ 2) _ W (C1ᴴ * (Xᴴ * Y) + (Xᴴ * Y)ᴴ * C1) hW
    (fun a b hab => hinj a b ((pow_left_inj₀ (hc0 a) (hc0 b) two_ne_zero).1 hab)) h3
    (h1.symm.trans hd) (Fin.rev j)
  rw [Fin.rev_rev] at hs
  have hval : ((C1ᴴ * (Xᴴ * Y) + (Xᴴ * Y)ᴴ * C1) j j).re = 2 * c j * (C1 j j).re := by
    rw [hXY, lkD_star, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      conjTranspose_apply, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul,
      Complex.star_def, Complex.conj_re]
    ring
  have hq1 := hq (Fin.rev j)
  rw [hs, hval, h3, Fin.rev_rev] at hq1
  have hq2 := ml_sqrt_quot (t := fun m => t (φ m)) (a0 := 1 - c j ^ 2)
    (a := fun m => 1 - (eigs _ (hMm (φ m))).getD ((Fin.rev j : Fin 3) : ℕ) 0)
    (q := -(2 * c j * (C1 j j).re)) hpos (fun m => htp _) (ht0.comp hφ.tendsto_atTop)
    (hq1.neg.congr fun m => by rw [← neg_div]; congr 1; ring)
  have e1 : -(2 * c j * (C1 j j).re) / (2 * Real.sqrt (1 - c j ^ 2)) =
      -(c j * (C1 j j).re) / lkTau c j := by
    rw [lkTau_of_lt c j j.2, show -(2 * c j * (C1 j j).re) = 2 * -(c j * (C1 j j).re) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [e1] at hq2
  refine hq2.congr fun m => ?_
  rw [lk_sines_principal X Y c hc hc0 hXY hM j, lk_sines_getD _ _ (hMm (φ m)) j j.2, hrev]

/-- **First variation.** -/
theorem ml_var (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (c : Fin 3 → ℝ) (L : ℝ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : StrictMono c)
    (hL : 0 ≤ L) (hs3 : spread A hA 3 = 0) (hmax : TotalBound 6 L)
    (hatt : total A X Y hX hY = L * bound A X Y hA hM) (h kap e : Fin 3 → ℝ)
    (hh : h = fun i : Fin 3 => (eigs _ hX).getD (i : ℕ) 0)
    (hk : kap = fun i : Fin 3 => (eigs _ hY).getD (i : ℕ) 0)
    (he : ∀ i, e i * e i = 1) (hsg : ∀ i, e i * (h i - kap i) = |h i - kap i|)
    (U V : LkM 3 3) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hHU : Xᴴ * A * X = U * lkD h * Uᴴ) (hKV : Yᴴ * A * Y = V * lkD kap * Vᴴ)
    (S S' : LkM 6 6) (hS : Sᴴ = -S) (hS' : S'ᴴ = -S') :
    ∃ M N : LkM 3 3, MlAdm (Xᴴ * A * X) U h e M ∧ MlAdm (Yᴴ * A * Y) V kap e N ∧
      (M * (Xᴴ * (A * S - S * A) * X)).trace.re - (N * (Yᴴ * (A * S' - S' * A) * Y)).trace.re +
        (lkD (fun l : Fin 3 => L * spread A hA ((l : ℕ) + 1) * c l / lkTau c l) *
          (Xᴴ * (S' - S) * Y)).trace.re ≤ 0 := by
  obtain ⟨t, htp, ht0⟩ : ∃ t : ℕ → ℝ, (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) :=
    ⟨fun m => 1 / ((m : ℝ) + 1), fun m => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨Q, hQ, hQD⟩ := ml_cayley S hS ht0
  obtain ⟨Q', hQ', hQD'⟩ := ml_cayley S' hS' ht0
  obtain ⟨Xm, hXm⟩ : ∃ Xm : ℕ → LkM 6 3, Xm = fun m => Q m * X := ⟨_, rfl⟩
  obtain ⟨Ym, hYm⟩ : ∃ Ym : ℕ → LkM 6 3, Ym = fun m => Q' m * Y := ⟨_, rfl⟩
  have dX : MlD t Xm X (S * X) := by
    have h1 := MlD.mul ht0 hQD (MlD.const X)
    rw [Matrix.one_mul, Matrix.mul_zero, add_zero] at h1
    rw [hXm]; exact h1
  have dY : MlD t Ym Y (S' * Y) := by
    have h1 := MlD.mul ht0 hQD' (MlD.const Y)
    rw [Matrix.one_mul, Matrix.mul_zero, add_zero] at h1
    rw [hYm]; exact h1
  have uX : ∀ m, (Xm m)ᴴ * Xm m = 1 := fun m => by
    rw [hXm]
    show (Q m * X)ᴴ * (Q m * X) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q m)ᴴ, hQ, Matrix.one_mul, hXX]
  have uY : ∀ m, (Ym m)ᴴ * Ym m = 1 := fun m => by
    rw [hYm]
    show (Q' m * Y)ᴴ * (Q' m * Y) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q' m)ᴴ, hQ', Matrix.one_mul, hYY]
  have dform : ∀ (Z : LkM 6 3) (R : LkM 6 6) (Zm : ℕ → LkM 6 3), Rᴴ = -R → MlD t Zm Z (R * Z) →
      MlD t (fun m => (Zm m)ᴴ * A * Zm m) (Zᴴ * A * Z) (Zᴴ * (A * R - R * A) * Z) := by
    intro Z R Zm hR hZ
    have h1 := MlD.mul ht0 (MlD.mul ht0 hZ.star (MlD.const A)) hZ
    have h2 : ((R * Z)ᴴ * A + Zᴴ * (0 : LkM 6 6)) * Z + Zᴴ * A * (R * Z) = Zᴴ * (A * R - R * A) * Z := by
      rw [conjTranspose_mul, hR, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [h2] at h1
    exact h1
  have dH := dform X S Xm hS dX
  have dK := dform Y S' Ym hS' dY
  have dC : MlD t (fun m => (Xm m)ᴴ * Ym m) (Xᴴ * Y) (Xᴴ * (S' - S) * Y) := by
    have h1 := MlD.mul ht0 dX.star dY
    have h2 : (S * X)ᴴ * Y + Xᴴ * (S' * Y) = Xᴴ * (S' - S) * Y := by
      rw [conjTranspose_mul, hS, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [h2] at h1
    exact h1
  have hHm : ∀ m, ((Xm m)ᴴ * A * Xm m).IsHermitian := fun m =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hKm : ∀ m, ((Ym m)ᴴ * A * Ym m).IsHermitian := fun m =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hMm : ∀ m, (((Xm m)ᴴ * Ym m)ᴴ * ((Xm m)ᴴ * Ym m)).IsHermitian := fun m =>
    isHermitian_conjTranspose_mul_self _
  obtain ⟨φ, hφ, U', hU', -, hHU', qH⟩ := ml_quot _ _ hX _ hHm htp ht0 dH
  obtain ⟨ψ, hψ, V', hV', -, hKV', qK⟩ := ml_quot _ _ hY _ (fun m => hKm (φ m))
    (fun m => htp (φ m)) (ht0.comp hφ.tendsto_atTop) (dK.comp hφ)
  obtain ⟨χ, hχ, qS⟩ := ml_sine_quot (t := fun m => t (φ (ψ m))) (fun m => htp _)
    ((ht0.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) c hc.monotone hc0
    (fun i j hij => hc.injective hij) X Y hXY (fun m => Xm (φ (ψ m))) (fun m => Ym (φ (ψ m)))
    _ hM (fun m => hMm _) ((dC.comp hφ).comp hψ)
  refine ⟨U' * lkD e * U'ᴴ, V' * lkD e * V'ᴴ,
    ml_adm_mem _ U U' h e he hU hU' hHU (by rw [hh]; exact hHU'),
    ml_adm_mem _ V V' kap e he hV hV' hKV (by rw [hk]; exact hKV'), ?_⟩
  have c01 : c 0 < 1 := (hc (by decide : (0 : Fin 3) < 2)).trans_le (hc1 2)
  have c11 : c 1 < 1 := (hc (by decide : (1 : Fin 3) < 2)).trans_le (hc1 2)
  have q0 := qS 0 c01
  have q1 := qS 1 c11
  -- limit of the quotients of `F - L R`
  have lH := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    ((((qH i).comp hψ.tendsto_atTop).comp hχ.tendsto_atTop).sub
      ((qK i).comp hχ.tendsto_atTop)).const_mul (e i)
  have lB := ((q0.const_mul (spread A hA 1)).add (q1.const_mul (spread A hA 2))).const_mul L
  have hle := le_of_tendsto' (lH.sub lB) (b := (0 : ℝ)) fun m => ?_
  · -- identify the limit
    have trM : ∀ (P : LkM 3 3) (Z : LkM 3 3), (P * lkD e * Pᴴ * Z).trace.re =
        ∑ i, e i * ((Pᴴ * Z * P) i i).re := by
      intro P Z
      rw [← ml_tr_diag, ml_tr_cyc, trace_mul_comm]
    rw [trM, trM, ml_tr_diag]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at hle ⊢
    rw [show (2 + 1 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl, hs3]
    refine le_trans (le_of_eq ?_) hle
    ring
  · -- the inequality at each step
    obtain ⟨n, hn⟩ : ∃ n, n = φ (ψ (χ m)) := ⟨_, rfl⟩
    have hT := hmax A (Xm n) (Ym n) hA (hHm n) (hKm n) (hMm n) (uX n) (uY n)
    have h1 : ∑ i : Fin 3, e i * ((eigs _ (hHm n)).getD (i : ℕ) 0 -
        (eigs _ (hKm n)).getD (i : ℕ) 0) ≤ total A (Xm n) (Ym n) (hHm n) (hKm n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases mul_self_eq_one_iff.1 (he i) with h | h
      · rw [h, one_mul]; exact le_abs_self _
      · rw [h, neg_one_mul]; exact neg_le_abs _
    have h2 : ∑ i : Fin 3, e i * (h i - kap i) = total A X Y hX hY := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsg, hh, hk]
    have h3 : ∀ (X Y : LkM 6 3) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), bound A X Y hA hM =
        spread A hA 1 * (sines X Y hM).getD 0 0 + spread A hA 2 * (sines X Y hM).getD 1 0 := by
      intro X Y hM
      unfold bound
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hs3, zero_mul,
        add_zero]
    have h4 := (h1.trans hT).trans_eq (congrArg (L * ·) (h3 _ _ _))
    have h5 := h2.trans (hatt.trans (congrArg (L * ·) (h3 _ _ _)))
    have htn := htp n
    have key : (∑ i : Fin 3, e i * ((eigs _ (hHm n)).getD (i : ℕ) 0 -
        (eigs _ (hKm n)).getD (i : ℕ) 0) - ∑ i : Fin 3, e i * (h i - kap i) -
        L * (spread A hA 1 * (sines _ _ (hMm n)).getD 0 0 +
          spread A hA 2 * (sines _ _ (hMm n)).getD 1 0) +
        L * (spread A hA 1 * (sines X Y hM).getD 0 0 +
          spread A hA 2 * (sines X Y hM).getD 1 0)) / t n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) htn.le
    refine le_trans (le_of_eq ?_) key
    subst hn
    rw [hh, hk]
    simp only [Function.comp, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

/-- **Multipliers and equations (E).** -/
theorem ml_mult (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (c : Fin 3 → ℝ) (L : ℝ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : StrictMono c)
    (hL : 0 ≤ L) (hs3 : spread A hA 3 = 0) (hmax : TotalBound 6 L)
    (hatt : total A X Y hX hY = L * bound A X Y hA hM) (h kap e g : Fin 3 → ℝ)
    (hh : h = fun i : Fin 3 => (eigs _ hX).getD (i : ℕ) 0)
    (hk : kap = fun i : Fin 3 => (eigs _ hY).getD (i : ℕ) 0)
    (he : ∀ i, e i * e i = 1) (hsg : ∀ i, e i * (h i - kap i) = |h i - kap i|)
    (hg : ∀ i : Fin 3, g i = L / 2 * spread A hA ((i : ℕ) + 1) * lkTau c i)
    (U V : LkM 3 3) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hHU : Xᴴ * A * X = U * lkD h * Uᴴ) (hKV : Yᴴ * A * Y = V * lkD kap * Vᴴ) :
    ∃ M N : LkM 3 3, MlAdm (Xᴴ * A * X) U h e M ∧ MlAdm (Yᴴ * A * Y) V kap e N ∧
      Yᴴ * A * X * M = lkD c * (Xᴴ * A * X * M - lkD g) ∧
      N * (Yᴴ * A * X) = (N * (Yᴴ * A * Y) + lkD g) * lkD c := by
  obtain ⟨M, N, aM, aN, h1, h2⟩ := ml_sep A hA X Y
    (fun l : Fin 3 => L * spread A hA ((l : ℕ) + 1) * c l / lkTau c l)
    {M | MlAdm (Xᴴ * A * X) U h e M} {N | MlAdm (Yᴴ * A * Y) V kap e N}
    (ml_adm_convex _ _ _ _) (ml_adm_convex _ _ _ _) (ml_adm_compact _ _ _ _)
    (ml_adm_compact _ _ _ _) (fun M hM => MlAdm.herm hM) (fun M hM => MlAdm.herm hM)
    (fun S S' hS hS' => ml_var A hA X Y c L hX hY hM hXX hYY hXY hc0 hc1 hc hL hs3 hmax hatt
      h kap e hh hk he hsg U V hU hV hHU hKV S S' hS hS')
  have aM : MlAdm (Xᴴ * A * X) U h e M := aM
  have aN : MlAdm (Yᴴ * A * Y) V kap e N := aN
  have hYX := lk_cos_symm X Y c hXY
  have hcg : ∀ l : Fin 3, c l * g l =
      L * spread A hA ((l : ℕ) + 1) * c l / lkTau c l * (1 - c l ^ 2) / 2 := by
    intro l
    have h3 : lkTau c l ^ 2 = 1 - c l ^ 2 := by
      rw [lkTau_of_lt c l l.2]
      exact Real.sq_sqrt (by nlinarith [hc0 l, hc1 l])
    rw [hg, ← h3]
    by_cases h4 : lkTau c l = 0
    · rw [h4]; simp
    · field_simp
  exact ⟨M, N, aM, aN, ml_eqX A X Y M _ c g hXX hYY hYX hcg aM.comm h1,
    ml_eqY A X Y N _ c g hXX hYY hYX hcg aN.comm h2⟩

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.MultipliersF

section -- RitzK3.Multipliers

/-
LINK 3: an extremiser gives the 3 x 3 core data (steps 3.6, 3.7, 3.8). Assembly.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

theorem ml_psd (M : LkM 3 3) (hM : Mᴴ = M) (h : ∀ v, lkN (M *ᵥ v) ≤ lkN v) :
    (1 - M * M).PosSemidef := by
  have hH : (1 - M * M).IsHermitian := by
    show (1 - M * M)ᴴ = 1 - M * M
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hM]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have h1 : 0 ≤ (star v ⬝ᵥ ((1 - M * M) *ᵥ v)).re := by
    have h2 : lkR v ((1 - M * M) *ᵥ v) = lkN v - lkN (M *ᵥ v) := by
      rw [sub_mulVec, one_mulVec, lkR_sub, ← mulVec_mulVec, lkR_mulVec, hM]
      rfl
    show 0 ≤ lkR v ((1 - M * M) *ᵥ v)
    rw [h2]
    exact sub_nonneg.2 (h v)
  have h3 : (star v ⬝ᵥ ((1 - M * M) *ᵥ v)).im = 0 := by
    have h4 : Star.star (star v ⬝ᵥ ((1 - M * M) *ᵥ v)) = star v ⬝ᵥ ((1 - M * M) *ᵥ v) := by
      rw [← star_dotProduct_star, star_star, star_mulVec, hH.eq, ← dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.1 h4
  exact Complex.le_def.2 ⟨h1, h3.symm⟩

/-- **LINK 3.** -/
theorem multipliersExist_proved : MultipliersExist := by
  rintro ⟨E⟩
  obtain ⟨A, X, Y, c, L, hA, hX, hY, hM, hXX, hYY, hXY, hc0, hc, hc1, hL, hs3, hR, hatt, hmax⟩ := E
  have h6 : 6 ≤ 6 := le_rfl
  have hB : bound A X Y hA hM = ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j :=
    Finset.sum_congr rfl fun j hj => by
      rw [lk_sines_tau X Y c hc hc0 hXY hM j (Finset.mem_range.1 hj)]
  -- the extremiser beats the bound
  have hbeat : ¬ total A X Y hX hY ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
    rw [← hB, hatt]
    intro h
    nlinarith
  have hc01 : c 0 < c 1 := lt_of_le_of_ne (hc (by decide)) fun h =>
    hbeat (ml_step6 h6 A hA X Y hXX hYY c hc hc0 hXY (Or.inl h) hX hY)
  have hc12 : c 1 < c 2 := lt_of_le_of_ne (hc (by decide)) fun h =>
    hbeat (ml_step6 h6 A hA X Y hXX hYY c hc hc0 hXY (Or.inr h) hX hY)
  have hcs : StrictMono c := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · exact hc01
    · exact hc12
  have hs1 := sp_spread_nonneg A hA 1
  have hs2 : 0 < spread A hA 2 := by
    refine lt_of_le_of_ne (sp_spread_nonneg A hA 2) fun h => hbeat ?_
    have h1 := ml_step4 h6 A hA X Y hXX hYY c hc hc0 hXY hX hY
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 ⊢
    norm_num only at h1 ⊢
    rw [← h, hs3] at h1 ⊢
    linarith
  have hs21 : spread A hA 2 ≤ spread A hA 1 := by
    have e1 := sp_getD_antitone A hA 0 1 (by norm_num) (by norm_num)
    have e2 := sp_getD_antitone A hA 4 5 (by norm_num) (by norm_num)
    unfold spread
    rw [if_pos (by norm_num), if_pos (by norm_num)]
    norm_num only
    linarith
  have ht0 : lkTau c 0 = Real.sqrt (1 - c 0 ^ 2) := lkTau_of_lt c 0 (by norm_num)
  have ht1 : lkTau c 1 = Real.sqrt (1 - c 1 ^ 2) := lkTau_of_lt c 1 (by norm_num)
  have c1lt : c 1 < 1 := hc12.trans_le (hc1 2)
  have t1p : 0 < lkTau c 1 := by
    rw [ht1]
    exact Real.sqrt_pos.2 (by nlinarith [hc0 1])
  have t10 : lkTau c 1 < lkTau c 0 := by
    rw [ht0, ht1]
    exact Real.sqrt_lt_sqrt (by nlinarith [hc0 1]) (by nlinarith [hc0 0])
  -- Ritz values and signs
  obtain ⟨U, h, hhm, hhe, hU, -, hHU⟩ := sp_diag _ hX
  obtain ⟨V, kap, hkm, hke, hV, -, hKV⟩ := sp_diag _ hY
  have hh : h = fun i : Fin 3 => (eigs _ hX).getD (i : ℕ) 0 := funext fun i => (hhe i).symm
  have hk : kap = fun i : Fin 3 => (eigs _ hY).getD (i : ℕ) 0 := funext fun i => (hke i).symm
  have hT : total A X Y hX hY = ∑ i, |h i - kap i| := by
    rw [hh, hk]; rfl
  obtain ⟨e, hee⟩ : ∃ e : Fin 3 → ℝ, e = fun i => if kap i < h i then 1 else -1 := ⟨_, rfl⟩
  have he : ∀ i, e i * e i = 1 := by
    intro i
    rw [hee]
    show (if kap i < h i then (1 : ℝ) else -1) * (if kap i < h i then 1 else -1) = 1
    split_ifs <;> norm_num
  have hsg : ∀ i, e i * (h i - kap i) = |h i - kap i| := by
    intro i
    rw [hee]
    show (if kap i < h i then (1 : ℝ) else -1) * (h i - kap i) = _
    split_ifs with hi
    · rw [one_mul, abs_of_pos (sub_pos.2 hi)]
    · rw [neg_one_mul, abs_of_nonpos (sub_nonpos.2 (not_lt.1 hi))]
  have hdelta : ∀ i, h i ≠ kap i := by
    intro i hi
    apply hbeat
    have h1 := lk_subset 2 (Or.inr rfl) 6 A X Y hA hX hY hM hXX hYY (Finset.univ.erase i) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    have h2 : total A X Y hX hY = ∑ j ∈ Finset.univ.erase i, |(eigs _ hX).getD (j : ℕ) 0 -
        (eigs _ hY).getD (j : ℕ) 0| := by
      unfold total
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hhe, hke, hi, sub_self, abs_zero,
        zero_add]
    rw [← hB, h2]
    unfold bound
    rw [Finset.sum_range_succ _ 2, hs3, zero_mul, add_zero]
    exact h1
  have hsame := ml_same h6 A hA X Y hXX hYY c hc hc0 hXY hX hY
  have hsame' : |∑ i, (h i - kap i)| ≤
      ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
    rw [hh, hk]; exact hsame
  have hmixed : ∃ i j, e i = 1 ∧ e j = -1 := by
    by_contra hno
    apply hbeat
    refine le_trans ?_ hsame'
    rw [hT]
    by_cases h1 : ∃ i, e i = 1
    · obtain ⟨i, hi⟩ := h1
      have h2 : ∀ j, e j = 1 := fun j =>
        (mul_self_eq_one_iff.1 (he j)).resolve_right fun hj => hno ⟨i, j, hi, hj⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (le_abs_self _)
      rw [← hsg, h2, one_mul]
    · have h2 : ∀ j, e j = -1 := fun j =>
        (mul_self_eq_one_iff.1 (he j)).resolve_left fun hj => h1 ⟨j, hj⟩
      refine le_trans (le_of_eq ?_) (neg_le_abs _)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hsg, h2, neg_one_mul]
  -- multipliers
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ℝ,
      g = fun i : Fin 3 => L / 2 * spread A hA ((i : ℕ) + 1) * lkTau c i := ⟨_, rfl⟩
  have g0 : g 0 = L / 2 * spread A hA 1 * lkTau c 0 := by rw [hg]; rfl
  have g1 : g 1 = L / 2 * spread A hA 2 * lkTau c 1 := by rw [hg]; rfl
  have g2 : g 2 = 0 := by
    have h1 : g 2 = L / 2 * spread A hA 3 * lkTau c 2 := by rw [hg]; rfl
    rw [h1, hs3, mul_zero, zero_mul]
  have hL2 : 0 < L / 2 := by linarith
  obtain ⟨M, N, aM, aN, eX, eY⟩ := ml_mult A hA X Y c L hX hY hM hXX hYY hXY hc0 hc1 hcs
    (by linarith) hs3 hmax hatt h kap e g hh hk he hsg (fun i => congrFun hg i) U V hU hV hHU hKV
  refine ⟨{
    c := c, g := g, h := h, kap := kap, e := e, H := Xᴴ * A * X, K := Yᴴ * A * Y,
    T := Yᴴ * A * X, M := M, N := N, U := U, V := V
    c_zero := hc0 0, c_01 := hc01, c_12 := hc12, c_two := hc1 2
    g_01 := ?_, g_1 := ?_, g_2 := g2
    U_unitary := hU, V_unitary := hV, h_antitone := hhm, kap_antitone := hkm
    H_eq := hHU, K_eq := hKV, delta_ne := hdelta, e_eq := fun i => congrFun hee i
    mixed := hmixed, M_herm := aM.herm, N_herm := aN.herm
    M_contraction := ml_psd M aM.herm aM.contr, N_contraction := ml_psd N aN.herm aN.contr
    M_comm := aM.comm, N_comm := aN.comm, M_trace := aM.tr, N_trace := aN.tr
    eqX := eX, eqY := eY, value := ?_, no_decoupling := ?_ }⟩
  · rw [g0, g1, mul_assoc, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hL2
    exact (mul_lt_mul_of_pos_left t10 hs2).trans_le
      (mul_le_mul_of_nonneg_right hs21 (t1p.trans t10).le)
  · rw [g1]
    exact mul_pos (mul_pos hL2 hs2) t1p
  · rw [aM.val, aN.val, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ i, (e i * h i - e i * kap i) = total A X Y hX hY := by
      rw [hT]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hsg]
    rw [h1, hatt, hB, g0, g1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only
    rw [hs3]
    ring
  · rintro ⟨i, hi⟩
    exact hbeat (ml_dec h6 A hA X Y hXX hYY c hc hc0 hXY hX hY i hi)

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.Multipliers

section -- RitzK3.Final

/-
PARTIAL: `k = 3` only. The registry entry asks for every `k`; this does not settle it.
-/

namespace OMA.S_g_knyazev_argentati_sine.K3

/-- **The k = 3 case of the registry statement**, for every `d` and every `m ≤ 3`. PARTIAL. -/
theorem registryK3_proved : RegistryK3 :=
  registryK3_of_links subsetBound_three_one_proved subsetBound_three_two_proved
    reductionToSix_proved extremiserExists_proved multipliersExist_proved coreImpossible_proved

end OMA.S_g_knyazev_argentati_sine.K3

end -- RitzK3.Final
