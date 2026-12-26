/-
PARTIAL (k = 3 only). Compiles, no `sorry`. Theorem: `registryK3_proved` in `Final.lean`.

The public registry statement `main` asks for every k; this development proves k = 3 only and
does not solve `main`. The namespace and the four definitions are copied verbatim from the
registry file, so do not import both. Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import Mathlib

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
