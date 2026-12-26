import RitzEnd.Extend

/-!
Module 1: flags of an orthonormal eigenbasis, summation by parts against a flag, eigenvalue
comparison for a compression, and the compression lemma for a principal pair.
Indices are zero-based.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. Definitions -/

/-- Span of the columns `a < r` of `f`. -/
def low {k : ℕ} (f : Mat k k) (r : ℕ) : Submodule ℂ (Fin k → ℂ) :=
  Submodule.span ℂ {v | ∃ a : Fin k, a.val < r ∧ v = fun b => f b a}

/-- Span of the columns `a ≥ r` of `f`. -/
def high {k : ℕ} (f : Mat k k) (r : ℕ) : Submodule ℂ (Fin k → ℂ) :=
  Submodule.span ℂ {v | ∃ a : Fin k, r ≤ a.val ∧ v = fun b => f b a}

def ip {k : ℕ} (u v : Fin k → ℂ) : ℂ := star u ⬝ᵥ v

/-- Trace of `M` compressed to the first `r` columns of `f`. -/
def partialTr {k : ℕ} (f M : Mat k k) (r : ℕ) : ℝ :=
  ∑ a : Fin k, if a.val < r then (star (fun b => f b a) ⬝ᵥ (M *ᵥ fun b => f b a)).re else 0

/-! ## 2. Spans of columns -/

/-- Span of the columns of `f` selected by `P`. -/
def colSpan {k : ℕ} (f : Mat k k) (P : Fin k → Prop) : Submodule ℂ (Fin k → ℂ) :=
  Submodule.span ℂ {v | ∃ a : Fin k, P a ∧ v = fun b => f b a}

theorem low_eq {k : ℕ} (f : Mat k k) (r : ℕ) : low f r = colSpan f fun a => a.val < r := rfl

theorem high_eq {k : ℕ} (f : Mat k k) (r : ℕ) : high f r = colSpan f fun a => r ≤ a.val := rfl

theorem coord_col {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (a b : Fin k) :
    spCoord f a (fun s => f s b) = if a = b then 1 else 0 := by
  have h : (fᴴ * f) a b = if a = b then 1 else 0 := by rw [hf, Matrix.one_apply]
  exact h

theorem sum_col {k : ℕ} (f : Mat k k) (g : Fin k → ℂ) :
    ∑ a, g a • (fun s => f s a) = f *ᵥ g := by
  funext s
  rw [Finset.sum_apply]
  show _ = ∑ a, f s a * g a
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

theorem sum_coord {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (v : Fin k → ℂ) :
    ∑ a, spCoord f a v • (fun s => f s a) = v := by
  have h1 : f * fᴴ = 1 := mul_eq_one_comm.1 hf
  have h2 : f *ᵥ (fᴴ *ᵥ v) = v := by rw [mulVec_mulVec, h1, one_mulVec]
  exact (sum_col f fun a => spCoord f a v).trans h2

theorem mem_colSpan_iff {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (P : Fin k → Prop)
    (v : Fin k → ℂ) : v ∈ colSpan f P ↔ ∀ a, ¬ P a → spCoord f a v = 0 := by
  classical
  constructor
  · intro hv a ha
    have hle : colSpan f P ≤ LinearMap.ker (spCoord f a) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      rw [coord_col f hf, if_neg]
      rintro rfl
      exact ha hb
    exact LinearMap.mem_ker.1 (hle hv)
  · intro h
    rw [← sum_coord f hf v]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : P a
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · rw [h a ha, zero_smul]
      exact Submodule.zero_mem _

theorem finrank_colSpan {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (P : Fin k → Prop)
    [DecidablePred P] :
    Module.finrank ℂ (colSpan f P) = (Finset.univ.filter P).card := by
  have hli : LinearIndependent ℂ fun a : Fin k => fun s => f s a := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [sum_col] at hg
    have h : fᴴ *ᵥ (f *ᵥ g) = g := by rw [mulVec_mulVec, hf, one_mulVec]
    rw [hg, mulVec_zero] at h
    exact (congrFun h i).symm
  have hset : {v | ∃ a : Fin k, P a ∧ v = fun b => f b a} =
      Set.range fun a : {a // P a} => fun s => f s a.1 := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  unfold colSpan
  rw [hset]
  have hli' : LinearIndependent ℂ fun a : {a // P a} => fun s => f s a.1 :=
    hli.comp Subtype.val Subtype.val_injective
  exact (finrank_span_eq_card hli').trans (Fintype.card_subtype P)

theorem card_lt {k : ℕ} (r : ℕ) (hr : r ≤ k) :
    (Finset.univ.filter fun a : Fin k => a.val < r).card = r := by
  have h : (Finset.univ.filter fun a : Fin k => a.val < r) =
      Finset.univ.map (Fin.castLEEmb hr) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, Fin.ext rfl⟩
    · rintro ⟨b, rfl⟩
      exact b.2
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem finrank_low {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (hr : r ≤ k) :
    Module.finrank ℂ (low f r) = r := by
  rw [low_eq, finrank_colSpan f hf, card_lt r hr]

theorem finrank_high {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (hr : r ≤ k) :
    Module.finrank ℂ (high f r) = k - r := by
  rw [high_eq, finrank_colSpan f hf]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun a : Fin k => a.val < r)
  rw [card_lt r hr, Finset.card_univ, Fintype.card_fin] at h
  simp only [not_lt] at h
  omega

theorem mem_low_coord {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (v : Fin k → ℂ) :
    v ∈ low f r ↔ ∀ a : Fin k, r ≤ a.val → spCoord f a v = 0 := by
  rw [low_eq, mem_colSpan_iff f hf]
  simp only [not_lt]

theorem mem_high_coord {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (v : Fin k → ℂ) :
    v ∈ high f r ↔ ∀ a : Fin k, a.val < r → spCoord f a v = 0 := by
  rw [high_eq, mem_colSpan_iff f hf]
  simp only [not_le]

theorem ip_col {k : ℕ} (f : Mat k k) (a : Fin k) (v : Fin k → ℂ) :
    ip (fun b => f b a) v = spCoord f a v := rfl

theorem ip_swap {k : ℕ} (u v : Fin k → ℂ) : ip v u = star (ip u v) := star_dotProduct v u

theorem mem_high_iff {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (v : Fin k → ℂ) :
    v ∈ high f r ↔ ∀ u ∈ low f r, ip u v = 0 := by
  constructor
  · intro hv u hu
    have hle : low f r ≤ LinearMap.ker (dotProductBilin ℂ ℂ (star v)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      show ip v (fun b => f b a) = 0
      rw [ip_swap (fun b => f b a) v, ip_col, (mem_high_coord f hf r v).1 hv a ha, star_zero]
    have h : ip v u = 0 := LinearMap.mem_ker.1 (hle hu)
    rw [ip_swap v u, h, star_zero]
  · intro h
    refine (mem_high_coord f hf r v).2 fun a ha => ?_
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem mem_low_iff {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (v : Fin k → ℂ) :
    v ∈ low f r ↔ ∀ u ∈ high f r, ip u v = 0 := by
  constructor
  · intro hv u hu
    rw [ip_swap v u, (mem_high_iff f hf r u).1 hu v hv, star_zero]
  · intro h
    refine (mem_low_coord f hf r v).2 fun a ha => ?_
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)

/-! ## 3. Summation by parts -/

theorem sum_fin_lt {k : ℕ} (g : ℕ → ℝ) (r : ℕ) (hr : r ≤ k) :
    (∑ a : Fin k, if a.val < r then g a else 0) = ∑ i ∈ Finset.range r, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then g i else 0) k]
  symm
  have h : ∑ i ∈ Finset.range r, g i = ∑ i ∈ Finset.range r, if i < r then g i else 0 :=
    Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.1 hi)).symm
  rw [h]
  refine Finset.sum_subset (Finset.range_mono hr) fun i _ hi => ?_
  exact if_neg fun h' => hi (Finset.mem_range.2 h')

/-- Abel summation on `Fin k`: larger partial sums and the same total, against antitone weights. -/
theorem abel_fin {k : ℕ} (h e m : Fin k → ℝ) (hh : Antitone h)
    (hS : ∀ r ≤ k, (∑ a : Fin k, if a.val < r then e a else 0) ≤
      ∑ a : Fin k, if a.val < r then m a else 0)
    (hk : ∑ a, m a = ∑ a, e a) : ∑ a, h a * e a ≤ ∑ a, h a * m a := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    simp
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨E, hE⟩ : ∃ E : (Fin (n + 1) → ℝ) → ℕ → ℝ,
      ∀ x (a : Fin (n + 1)), E x a = x a :=
    ⟨fun x i => if h : i < n + 1 then x ⟨i, h⟩ else 0, fun x a => dif_pos a.2⟩
  have hp : ∀ x : Fin (n + 1) → ℝ, ∀ r ≤ n + 1,
      (∑ a : Fin (n + 1), if a.val < r then x a else 0) = ∑ i ∈ Finset.range r, E x i := by
    intro x r hr
    rw [← sum_fin_lt (E x) r hr]
    exact Finset.sum_congr rfl fun a _ => by rw [hE]
  have hq : ∀ x : Fin (n + 1) → ℝ, ∑ a, x a = ∑ i ∈ Finset.range (n + 1), E x i := by
    intro x
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => (hE x a).symm
  have hmain := abel_majorisation (E h) (E e) (E m) n
    (fun i hi => by
      have h1 := hE h ⟨i, by omega⟩
      have h2 := hE h ⟨i + 1, by omega⟩
      have h3 : h ⟨i + 1, by omega⟩ ≤ h ⟨i, by omega⟩ := hh (Fin.mk_le_mk.2 (Nat.le_succ i))
      rw [← h1, ← h2] at h3
      exact h3)
    (fun p hp' => by
      rw [← hp e p hp', ← hp m p hp']
      exact hS p hp')
    (by rw [← hq, ← hq]; exact hk.symm)
  have hw : ∀ x : Fin (n + 1) → ℝ,
      ∑ a, h a * x a = ∑ i ∈ Finset.range (n + 1), E h i * E x i := by
    intro x
    rw [← Fin.sum_univ_eq_sum_range (fun i => E h i * E x i)]
    exact Finset.sum_congr rfl fun a _ => by rw [hE, hE]
  rw [hw, hw]
  exact hmain

theorem trace_flag {k : ℕ} (f M : Mat k k) (h : Fin k → ℝ) :
    ((f * lkD h * fᴴ) * M).trace.re =
      ∑ a, h a * (star (fun b => f b a) ⬝ᵥ (M *ᵥ fun b => f b a)).re := by
  have h1 : ((f * lkD h * fᴴ) * M).trace = (lkD h * (fᴴ * M * f)).trace := by
    have h2 : (f * lkD h * fᴴ) * M = f * (lkD h * (fᴴ * M)) := by simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  unfold Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 : (fᴴ * M * f) a a = star (fun b => f b a) ⬝ᵥ (M *ᵥ fun b => f b a) := by
    rw [Matrix.mul_assoc]
    rfl
  rw [Matrix.diag_apply, Matrix.diagonal_mul, h3, Complex.re_ofReal_mul]

/-- `h` antitone; `e` = increments of the prescribed partial traces. -/
theorem trace_ge_of_partial {k : ℕ} (f M : Mat k k) (h e : Fin k → ℝ) (hh : Antitone h)
    (hS : ∀ r ≤ k, (∑ a : Fin k, if a.val < r then e a else 0) ≤ partialTr f M r)
    (hk : partialTr f M k = ∑ a, e a) :
    ∑ a, h a * e a ≤ ((f * diag h * fᴴ) * M).trace.re := by
  have h1 : ((f * diag h * fᴴ) * M).trace.re = _ := trace_flag f M h
  rw [h1]
  refine abel_fin h e _ hh hS ?_
  rw [← hk]
  unfold partialTr
  exact Finset.sum_congr rfl fun a _ => (if_pos a.2).symm

/-- The matching upper bound. -/
theorem trace_le_of_partial {k : ℕ} (f M : Mat k k) (h e : Fin k → ℝ) (hh : Antitone h)
    (hS : ∀ r ≤ k, partialTr f M r ≤ ∑ a : Fin k, if a.val < r then e a else 0)
    (hk : partialTr f M k = ∑ a, e a) :
    ((f * diag h * fᴴ) * M).trace.re ≤ ∑ a, h a * e a := by
  have h1 : ((f * diag h * fᴴ) * M).trace.re = _ := trace_flag f M h
  rw [h1]
  refine abel_fin h _ e hh hS ?_
  rw [← hk]
  unfold partialTr
  exact Finset.sum_congr rfl fun a _ => if_pos a.2

/-! ## 4. Eigenvalues of a compression whose range contains part of a flag -/

theorem finrank_comap_ge {n m : ℕ} (B : Mat m n) (L : Submodule ℂ (Fin m → ℂ))
    (hL : L ≤ LinearMap.range B.mulVecLin) :
    Module.finrank ℂ L ≤ Module.finrank ℂ (L.comap B.mulVecLin) := by
  have h := Submodule.finrank_map_le B.mulVecLin (L.comap B.mulVecLin)
  rwa [Submodule.map_comap_eq_self hL] at h

/-- If the range of the isometry `B` contains the top flag of dimension `j + 1`, the compression
keeps eigenvalue `j` at least as large. -/
theorem eig_ge_of_low {n m : ℕ} (H f : Mat m m) (η : Fin m → ℝ) (hη : Antitone η)
    (hf : fᴴ * f = 1) (hH : H = f * lkD η * fᴴ) (B : Mat m n) (hB : Bᴴ * B = 1)
    (hHB : (Bᴴ * H * B).IsHermitian) (j : ℕ) (hj : j < n) (i : Fin m) (hij : j ≤ i.val)
    (hr : low f (i.val + 1) ≤ LinearMap.range B.mulVecLin) :
    η i ≤ (eigs _ hHB).getD j 0 := by
  have hf' : f * fᴴ = 1 := mul_eq_one_comm.1 hf
  have hd := finrank_comap_ge B _ hr
  rw [finrank_low f hf _ i.2] at hd
  refine sp_courant_fischer_ge _ hHB ((low f (i.val + 1)).comap B.mulVecLin) (η i) j hj
    (by omega) fun z hz => ?_
  have hz' : ∀ a : Fin m, i.val + 1 ≤ a.val → spCoord f a (B *ᵥ z) = 0 :=
    (mem_low_coord f hf _ _).1 hz
  have h := sp_window_lower (spCoord f) η hη (B *ᵥ z) i
    fun a ha => hz' a (Fin.lt_def.1 (Finset.mem_Ioi.1 ha))
  rw [sp_coord_norm f hf', sp_coord_form H f η hH, sp_isometry B hB] at h
  rw [sp_compress]
  exact h

/-- Dual statement: the range contains the bottom flag from index `i` on. -/
theorem eig_le_of_high {n m : ℕ} (H f : Mat m m) (η : Fin m → ℝ) (hη : Antitone η)
    (hf : fᴴ * f = 1) (hH : H = f * lkD η * fᴴ) (B : Mat m n) (hB : Bᴴ * B = 1)
    (hHB : (Bᴴ * H * B).IsHermitian) (j : ℕ) (hj : j < n) (i : Fin m)
    (hij : n + i.val ≤ j + m)
    (hr : high f i.val ≤ LinearMap.range B.mulVecLin) :
    (eigs _ hHB).getD j 0 ≤ η i := by
  have hf' : f * fᴴ = 1 := mul_eq_one_comm.1 hf
  have hd := finrank_comap_ge B _ hr
  rw [finrank_high f hf _ i.2.le] at hd
  refine sp_courant_fischer_le _ hHB ((high f i.val).comap B.mulVecLin) (η i) j hj
    (by have := i.2; omega) fun z hz => ?_
  have hz' : ∀ a : Fin m, a.val < i.val → spCoord f a (B *ᵥ z) = 0 :=
    (mem_high_coord f hf _ _).1 hz
  have h := sp_window_upper (spCoord f) η hη (B *ᵥ z) i
    fun a ha => hz' a (Fin.lt_def.1 (Finset.mem_Iio.1 ha))
  rw [sp_coord_norm f hf', sp_coord_form H f η hH, sp_isometry B hB] at h
  rw [sp_compress]
  exact h

/-! ## 5. The compression lemma -/

theorem range_mul_le {m n p : ℕ} (M : Mat m n) (T : Mat n p) :
    LinearMap.range (M * T).mulVecLin ≤ LinearMap.range M.mulVecLin := by
  rintro _ ⟨z, rfl⟩
  refine ⟨T *ᵥ z, ?_⟩
  show M *ᵥ (T *ᵥ z) = (M * T) *ᵥ z
  rw [mulVec_mulVec]

theorem range_mul_eq {m n : ℕ} (M : Mat m n) (T T' : Mat n n) (h : T * T' = 1) :
    LinearMap.range (M * T).mulVecLin = LinearMap.range M.mulVecLin := by
  refine le_antisymm (range_mul_le M T) ?_
  have h1 := range_mul_le (M * T) T'
  rwa [Matrix.mul_assoc, h, Matrix.mul_one] at h1

/-- Ordered diagonalisation with eigenvalues increasing. -/
theorem diag_mono {n : ℕ} (G : Mat n n) (hG : G.IsHermitian) :
    ∃ (W : Mat n n) (mu : Fin n → ℝ), Monotone mu ∧
      (∀ i : Fin n, mu i = (eigs G hG).getD (n - 1 - i.val) 0) ∧
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ Wᴴ * G * W = lkD mu := by
  obtain ⟨U, lam, hlam, hg, hU1, hU2, hd⟩ := sp_diag G hG
  have hW1 : (U.submatrix id Fin.rev)ᴴ * U.submatrix id Fin.rev = 1 :=
    lk_isom_sub U hU1 Fin.rev Fin.rev_injective
  refine ⟨U.submatrix id Fin.rev, fun i => lam (Fin.rev i),
    fun a b hab => hlam (Fin.rev_le_rev.2 hab), fun i => ?_, hW1, mul_eq_one_comm.1 hW1, ?_⟩
  · show lam (Fin.rev i) = _
    rw [← hg (Fin.rev i), Fin.val_rev]
    congr 1
    omega
  · have h1 : Uᴴ * G * U = lkD lam := by
      have h2 : Uᴴ * (U * lkD lam * Uᴴ) * U = (Uᴴ * U) * lkD lam * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [hd, h2, hU1, Matrix.one_mul, Matrix.mul_one]
    have h3 : (U.submatrix id Fin.rev)ᴴ * G * U.submatrix id Fin.rev =
        (Uᴴ * G * U).submatrix Fin.rev Fin.rev := by
      ext a b
      rfl
    rw [h3, h1]
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [submatrix_apply, lkD_app, lkD_app]
    · rw [submatrix_apply, lkD_ne _ hab, lkD_ne _ fun h => hab (Fin.rev_injective h)]

/-- **Compression lemma.** Restrict a principal pair to `V = range B₀` and `W = C V`. The result is
again a principal pair, with cosines at least the old ones. -/
theorem compression {d k n : ℕ} (hn : n ≤ k) (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (hpos : ∀ i, 0 < c i) (B₀ : Mat k n) (hB₀ : Isometry B₀) :
    ∃ (B R : Mat k n) (γ : Fin n → ℝ),
      Isometry B ∧ Isometry R ∧
      LinearMap.range B.mulVecLin = LinearMap.range B₀.mulVecLin ∧
      LinearMap.range R.mulVecLin = LinearMap.range (diag c * B₀).mulVecLin ∧
      Principal (X * B) (Y * R) γ ∧ ∀ i : Fin n, c (Fin.castLE hn i) ≤ γ i := by
  have hX : Xᴴ * X = 1 := hP.1
  have hY : Yᴴ * Y = 1 := hP.2.1
  have hXY : Xᴴ * Y = lkD c := hP.2.2.1
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have hB₀' : B₀ᴴ * B₀ = 1 := hB₀
  obtain ⟨q, hq⟩ : ∃ q : Fin k → ℝ, ∀ i, q i = c i * c i := ⟨_, fun i => rfl⟩
  have hqm : Monotone q := fun a b hab => by
    rw [hq, hq]
    exact mul_self_le_mul_self (h0 a) (hm hab)
  have hCC : lkD c * lkD c = lkD q := by
    rw [lkD_mul]
    exact congrArg lkD (funext fun i => (hq i).symm)
  have hG : (B₀ᴴ * lkD q * B₀).IsHermitian := isHermitian_conjTranspose_mul_mul B₀ (lkD_herm q)
  obtain ⟨W, mu, hmum, hmue, hW1, hW2, hWd⟩ := diag_mono _ hG
  have hle : ∀ i : Fin n, q (Fin.castLE hn i) ≤ mu i := by
    intro i
    have hi := i.2
    have h1 := (sp_interlacing (lkD q) (lkD_herm q) B₀ hB₀' hG).2 (i.val + 1) (by omega) (by omega)
    have h2 := lk_eigs_diag_mono q hqm (lkD_herm q) (Fin.rev (Fin.castLE hn i))
    rw [Fin.rev_rev, Fin.val_rev] at h2
    have h3 : ((Fin.castLE hn i : Fin k) : ℕ) = i.val := rfl
    rw [h3] at h2
    rw [h2] at h1
    rw [hmue i, show n - 1 - i.val = n - (i.val + 1) by omega]
    exact h1
  have hmu : ∀ i, 0 < mu i := fun i => lt_of_lt_of_le (by
    rw [hq]
    exact mul_pos (hpos _) (hpos _)) (hle i)
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n → ℝ, ∀ i, γ i = Real.sqrt (mu i) := ⟨_, fun i => rfl⟩
  have hγ0 : ∀ i, 0 < γ i := fun i => by
    rw [hγ]
    exact Real.sqrt_pos.2 (hmu i)
  have hγ2 : ∀ i, γ i * γ i = mu i := fun i => by
    rw [hγ]
    exact Real.mul_self_sqrt (hmu i).le
  obtain ⟨B, hBdef⟩ : ∃ B : Mat k n, B = B₀ * W := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Mat n n, J = lkD fun i => (γ i)⁻¹ := ⟨_, rfl⟩
  have hJs : Jᴴ = J := by rw [hJ, lkD_star]
  obtain ⟨R, hRdef⟩ : ∃ R : Mat k n, R = lkD c * B * J := ⟨_, rfl⟩
  have hBB : Bᴴ * B = 1 := by
    have h : (B₀ * W)ᴴ * (B₀ * W) = Wᴴ * (B₀ᴴ * B₀) * W := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hBdef, h, hB₀', Matrix.mul_one, hW1]
  have hBq : Bᴴ * lkD q * B = lkD mu := by
    have h : (B₀ * W)ᴴ * lkD q * (B₀ * W) = Wᴴ * (B₀ᴴ * lkD q * B₀) * W := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hBdef, h, hWd]
  have hmuJ : lkD mu * J = lkD γ := by
    rw [hJ, lkD_mul]
    refine congrArg lkD (funext fun i => ?_)
    rw [← hγ2 i, mul_assoc, mul_inv_cancel₀ (hγ0 i).ne', mul_one]
  have hRR : Rᴴ * R = 1 := by
    have h : (lkD c * B * J)ᴴ * (lkD c * B * J) = J * (Bᴴ * (lkD c * lkD c) * B * J) := by
      rw [conjTranspose_mul, conjTranspose_mul, hJs, lkD_star]
      simp only [Matrix.mul_assoc]
    rw [hRdef, h, hCC, hBq, hmuJ, hJ, lkD_mul]
    exact lkD_one _ fun i => inv_mul_cancel₀ (hγ0 i).ne'
  have hXYn : (X * B)ᴴ * (Y * R) = lkD γ := by
    have h : (X * B)ᴴ * (Y * (lkD c * B * J)) = Bᴴ * ((Xᴴ * Y) * lkD c) * B * J := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hRdef, h, hXY, hCC, hBq, hmuJ]
  have hiso : ∀ (Z : Mat d k) (T : Mat k n), Zᴴ * Z = 1 → Tᴴ * T = 1 →
      (Z * T)ᴴ * (Z * T) = 1 := by
    intro Z T hZ hT
    have h : (Z * T)ᴴ * (Z * T) = Tᴴ * (Zᴴ * Z) * T := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h, hZ, Matrix.mul_one, hT]
  have hXB := hiso X B hX hBB
  have hYR := hiso Y R hY hRR
  refine ⟨B, R, γ, hBB, hRR, ?_, ?_, ⟨hXB, hYR, hXYn, ?_, fun i => (hγ0 i).le,
    lk_cos_le _ _ γ hXB hYR hXYn⟩, ?_⟩
  · rw [hBdef]
    exact range_mul_eq B₀ W Wᴴ hW2
  · have h : lkD c * B * J = (lkD c * B₀) * (W * J) := by
      rw [hBdef]
      simp only [Matrix.mul_assoc]
    rw [hRdef, h]
    refine range_mul_eq (lkD c * B₀) (W * J) (lkD γ * Wᴴ) ?_
    have h2 : J * lkD γ = 1 := by
      rw [hJ, lkD_mul]
      exact lkD_one _ fun i => inv_mul_cancel₀ (hγ0 i).ne'
    have h3 : W * J * (lkD γ * Wᴴ) = W * (J * lkD γ) * Wᴴ := by simp only [Matrix.mul_assoc]
    rw [h3, h2, Matrix.mul_one, hW2]
  · intro a b hab
    rw [hγ, hγ]
    exact Real.sqrt_le_sqrt (hmum hab)
  · intro i
    rw [hγ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← hq]
    exact hle i

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.finrank_low
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.finrank_high
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.mem_high_iff
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.trace_ge_of_partial
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.trace_le_of_partial
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.eig_ge_of_low
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.eig_le_of_high
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.compression
