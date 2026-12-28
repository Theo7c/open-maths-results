import PTD.Lem2
import PTD.Gyarfas

/-! # The Claim, the Theorem and the Corollary -/

namespace PTD
open SimpleGraph Finset
open scoped Classical

universe u

section
variable {V : Type*} {G : SimpleGraph V} {N : ℕ}

/-- (L4), peelable part. -/
theorem Peel.col {m w : ℕ} (hw : ∀ Q : Finset V, G.IsClique (Q : Set V) → #Q ≤ w)
    (Y : Finset V) (hY : Peel G m Y) : Col G Y (w + m) := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  by_cases hn : Y.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hn; subst hn; exact Col.empty _
  obtain ⟨v, hv, L, hL, hvL, hcard⟩ := hY Y Subset.rfl hn
  obtain ⟨c, c1, c2⟩ := ih (Y.erase v) (erase_ssubset hv) (hY.mono (erase_subset _ _) le_rfl)
  let S := Y.filter fun w => G.Adj v w
  have hS : #S < w + m := by
    have a : S ⊆ L.erase v ∪ Y.filter fun w => G.Adj v w ∧ w ∉ L := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      by_cases h : x ∈ L
      · exact mem_union_left _ (mem_erase.2 ⟨h2.ne', h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, h⟩)
    have b := (card_le_card a).trans (card_union_le _ _)
    have d := card_erase_add_one hvL
    have e := hw L hL.1
    omega
  obtain ⟨z, hz, hzS⟩ := exists_mem_notMem_of_card_lt_card (s := S.image c) (t := range (w + m))
    (by rw [card_range]; exact card_image_le.trans_lt hS)
  have hz' : ∀ x ∈ Y, G.Adj v x → c x ≠ z := fun x hx hvx e =>
    hzS (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hvx⟩, e⟩)
  refine ⟨fun x => if x = v then z else c x, ?_, ?_⟩
  · intro x hx
    by_cases h : x = v
    · simpa [h] using hz
    · simpa [h] using c1 x (mem_erase.2 ⟨h, hx⟩)
  · intro x hx y hy hxy
    by_cases h : x = v <;> by_cases h' : y = v <;> simp only [h, h', ite_true, ite_false]
    · exact absurd (h.trans h'.symm) hxy.ne
    · exact (hz' y hy (h ▸ hxy)).symm
    · exact hz' x hx (h' ▸ hxy.symm)
    · exact c2 x (mem_erase.2 ⟨h, hx⟩) y (mem_erase.2 ⟨h', hy⟩) hxy

/-- (L4). -/
theorem Low.col {m k w s : ℕ} (hw : ∀ Q : Finset V, G.IsClique (Q : Set V) → #Q ≤ w)
    (hs : ∀ Z, Sparse G N Z → Col G Z s) {X : Finset V} (h : Low G N m k X) :
    Col G X (w + m + k * s) := by
  obtain ⟨f, f1, f2, f3⟩ := h
  have : ∀ j, Col G (X.filter fun v => f v ≤ j) (w + m + j * s) := by
    intro j
    induction j with
    | zero => simpa using f2.col hw
    | succ j ih =>
      refine (ih.union (hs _ (f3 j))).mono (fun v hv => ?_) (by rw [Nat.succ_mul]; omega)
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      rcases Nat.lt_or_ge j (f v) with h | h
      · exact mem_union_right _ (mem_filter.2 ⟨h1, by omega⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)
  exact (this k).mono (fun v hv => mem_filter.2 ⟨hv, f1 v hv⟩) le_rfl

/-- The sequence `a_i = (m_i, k_i)`. -/
def aa (r N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 => (6 * (r + 1) * ((aa r N i).1 + N) + 3, 3 * (aa r N i).2 + 4)

theorem aa_mono1 (r N : ℕ) : Monotone fun i => (aa r N i).1 :=
  monotone_nat_of_le_succ fun i => by
    change (aa r N i).1 ≤ 6 * (r + 1) * ((aa r N i).1 + N) + 3
    nlinarith [Nat.zero_le (r * (aa r N i).1), Nat.zero_le (r * N)]

theorem aa_strict2 (r N : ℕ) : StrictMono fun i => (aa r N i).2 :=
  strictMono_nat_of_lt_succ fun i => by
    change (aa r N i).2 < 3 * (aa r N i).2 + 4
    omega

/-- `a_i`-low. -/
def LL (G : SimpleGraph V) (r N i : ℕ) (X : Finset V) : Prop :=
  Low G N (aa r N i).1 (aa r N i).2 X

theorem LL.mono {r i j : ℕ} {X Y : Finset V} (h : LL G r N i X) (hij : i ≤ j) (hY : Y ⊆ X) :
    LL G r N j Y :=
  Low.mono h hY (aa_mono1 r N hij) ((aa_strict2 r N).monotone hij)

theorem apply3 {t r : ℕ} (ht : 1 ≤ t) (hpath : ∀ p, ¬ IndPath G p t) (hN : 2 ≤ N) (u s : ℕ)
    (hs : 1 ≤ s) {X : Finset V} (hX : ¬ LL G r N (u + t * s) X) :
    ∃ j < t, ∃ C ⊆ X, ∃ p ∈ X, p ∉ C ∧ ¬ LL G r N (u + (j + 1) * s) C ∧
      LL G r N (u + j * s) (del G C p) := by
  refine lemma3 ht hpath (fun j Y => LL G r N (u + j * s) Y) (fun j => Low.empty (by omega) _ _)
    (fun j A B h hA hB => Low.union_anti h hA hB) (fun j Y v h => ?_) hX
  have hlt : u + j * s < u + (j + 1) * s := by rw [Nat.succ_mul]; omega
  have hsp : Sparse G N {v} := fun Q hQ _ => by
    have := card_le_card hQ
    rw [card_singleton] at this
    omega
  rw [erase_eq] at h
  exact (Low.add_one (by omega) hsp h).mono Subset.rfl (aa_mono1 r N hlt.le) (aa_strict2 r N hlt)

/-- **The Claim**: `V` is `a_{t^3}`-low. -/
theorem claim [Fintype V] (hG : DF G) {r : ℕ} (hpath : ∀ p, ¬ IndPath G p (r + 2))
    (hN : N = (r + 2) * 2 ^ (r + 2)) : LL G r N ((r + 2) ^ 3) (univ : Finset V) := by
  have hN2 : 2 ≤ N := by
    have : 1 ≤ 2 ^ (r + 2) := Nat.one_le_two_pow
    rw [hN]; nlinarith
  by_contra h0
  have ht : 1 ≤ r + 2 := by omega
  generalize htt : r + 2 = t at *
  obtain ⟨j₁, -, C₁, -, p₁, -, hp₁, h1, l1⟩ := apply3 (r := r) ht hpath hN2 0 (t * t)
    (Nat.mul_pos ht ht) (X := univ) (by rwa [show 0 + t * (t * t) = t ^ 3 by ring])
  obtain ⟨j₂, -, C₂, hC₂, p₂, hp₂', hp₂, h2, l2⟩ := apply3 (r := r) ht hpath hN2 (0 + j₁ * (t * t)) t
    ht (X := C₁) (by rwa [show 0 + j₁ * (t * t) + t * t = 0 + (j₁ + 1) * (t * t) by ring])
  obtain ⟨j₃, -, C₃, hC₃, p₃, hp₃', hp₃, h3, l3⟩ := apply3 (r := r) ht hpath hN2
    (0 + j₁ * (t * t) + j₂ * t) 1 le_rfl (X := C₂)
    (by rwa [show 0 + j₁ * (t * t) + j₂ * t + t * 1 = 0 + j₁ * (t * t) + (j₂ + 1) * t by ring])
  subst htt
  apply h3
  rw [show ∀ q, q + (j₃ + 1) * 1 = q + j₃ * 1 + 1 by intro q; ring]
  have n12 : p₁ ≠ p₂ := by rintro rfl; exact hp₁ hp₂'
  have n13 : p₁ ≠ p₃ := by rintro rfl; exact hp₁ (hC₂ hp₃')
  have n23 : p₂ ≠ p₃ := by rintro rfl; exact hp₂ hp₃'
  exact lemma2 hG hpath hN n12 n13 n23
    (l1.mono (by omega) (filter_subset_filter _ (hC₃.trans hC₂)))
    (l2.mono (by omega) (filter_subset_filter _ hC₃)) l3

end

theorem mainTheorem : MainTheorem.{u} := by
  intro t ht
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
  let N := (r + 2) * 2 ^ (r + 2)
  refine ⟨(aa r N ((r + 2) ^ 3)).1 + (aa r N ((r + 2) ^ 3)).2 * (r + 2) ^ N, ?_⟩
  intro V _ G hP hD
  have := Fintype.ofFinite V
  have hpath : ∀ p, ¬ IndPath G p (r + 2) := fun p hp => hP hp.isIndContained
  have hlow := claim (df_of_indFree hD) hpath (N := N) rfl
  obtain ⟨c, c1, c2⟩ := Low.col (w := G.cliqueNum) (s := (r + 2) ^ N)
    (fun Q hQ => hQ.card_le_cliqueNum)
    (fun Z hZ => gyarfas (by omega) hpath N Z fun Q hQ hcl => (hZ Q hQ hcl).le) hlow
  rw [← add_assoc]
  exact Colorable.chromaticNumber_le ⟨Coloring.mk (fun v => ⟨c v, c1 v (mem_univ v)⟩)
    fun {v w} h e => c2 v (mem_univ v) w (mem_univ w) h (Fin.mk.inj e)⟩

/-- A disjoint union of paths is an induced subgraph of a long path. -/
theorem pathUnion_embed {k : ℕ} (n : Fin k → ℕ) :
    ∃ t, 4 ≤ t ∧ (pathUnion n).IsIndContained (pathGraph t) := by
  let M := ∑ i, n i
  have hM : ∀ i, n i ≤ M := fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hx : ∀ x : Σ i, Fin (n i), x.2.val < M := fun x => x.2.2.trans_le (hM x.1)
  have hdiv : ∀ i a j b : ℕ, a ≤ M → b ≤ M → i * (M + 1) + a = j * (M + 1) + b →
      i = j ∧ a = b := by
    intro i a j b ha hb h
    have hij : i = j := by
      rcases lt_trichotomy i j with h' | h' | h'
      · have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt h')
        rw [Nat.succ_mul] at this; omega
      · exact h'
      · have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt h')
        rw [Nat.succ_mul] at this; omega
    subst hij
    exact ⟨rfl, by omega⟩
  refine ⟨k * (M + 1) + 4, by omega, ⟨⟨⟨fun x => ⟨x.1.val * (M + 1) + x.2.val, ?_⟩, ?_⟩, ?_⟩⟩⟩
  · have h1 := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt x.1.2)
    have h2 := hx x
    rw [Nat.succ_mul] at h1
    omega
  · intro x y hxy
    obtain ⟨h1, h2⟩ := hdiv _ _ _ _ (hx x).le (hx y).le (Fin.mk.inj hxy)
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    obtain rfl : i = j := Fin.ext h1
    obtain rfl : a = b := Fin.ext h2
    rfl
  · intro x y
    change (pathGraph _).Adj ⟨x.1.val * (M + 1) + x.2.val, _⟩ ⟨y.1.val * (M + 1) + y.2.val, _⟩ ↔
      (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val))
    rw [pathGraph_adj]
    constructor
    · rintro (h | h)
      · obtain ⟨h1, h2⟩ := hdiv _ _ _ _ (hx x) (hx y).le ((add_assoc _ _ _).symm.trans h)
        exact ⟨Fin.ext h1, Or.inl h2⟩
      · obtain ⟨h1, h2⟩ := hdiv _ _ _ _ (hx y) (hx x).le ((add_assoc _ _ _).symm.trans h)
        exact ⟨(Fin.ext h1).symm, Or.inr h2⟩
    · rintro ⟨h1, h⟩
      have h2 : x.1.val * (M + 1) = y.1.val * (M + 1) := by rw [h1]
      change x.1.val * (M + 1) + x.2.val + 1 = y.1.val * (M + 1) + y.2.val ∨
        y.1.val * (M + 1) + y.2.val + 1 = x.1.val * (M + 1) + x.2.val
      omega

theorem mainCorollary : MainCorollary.{u} := by
  rintro W F ⟨k, n, ⟨e⟩⟩
  obtain ⟨t, ht, hemb⟩ := pathUnion_embed n
  obtain ⟨c, hc⟩ := mainTheorem.{u} t ht
  exact ⟨c, fun V _ G hF hD => hc V G (fun h => hF ((e.isIndContained.trans hemb).trans h)) hD⟩

end PTD

#print axioms PTD.mainTheorem
#print axioms PTD.mainCorollary
