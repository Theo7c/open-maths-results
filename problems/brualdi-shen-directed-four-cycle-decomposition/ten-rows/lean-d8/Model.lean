/-
Layer 1: columns, nets, symmetry, and the facts about a smallest failing array (rules Z, F, R, S).
Nothing here mentions certificates.
-/
import Mathlib
import Checker

open scoped Pointwise
namespace D8

/-- (number of paths a → b) − (number of paths b → a) -/
abbrev Net := ℕ → ℕ → ℤ
def net (E : Multiset (ℕ × ℕ)) : Net := fun a b => (E.count (a, b) : ℤ) - E.count (b, a)

/-- signed number of path ends needed in row `i` (row 8 is the auxiliary row) -/
def need (c i : ℕ) : ℤ :=
  if i < 8 then sgn c i else if i = 8 then -(∑ k ∈ Finset.range 8, sgn c k) else 0

/-- `E` is a set of paths using every row of the column exactly as often as needed -/
def Til (c : ℕ) (E : Multiset (ℕ × ℕ)) : Prop :=
  ∀ i, (E.map Prod.fst).count i = (need c i).toNat ∧ (E.map Prod.snd).count i = (-need c i).toNat

def nets (c : ℕ) : Set Net := {N | ∃ E, Til c E ∧ net E = N}
/-- all total nets of an array, given as a multiset of columns -/
def Nets (A : Multiset ℕ) : Set Net := (A.map nets).sum

def Valid (c : ℕ) : Prop := isValid c = true
def SumZ (A : Multiset ℕ) : Prop := ∀ i < 8, (A.map (sgn · i)).sum = 0
def Good (A : Multiset ℕ) : Prop := (0 : Net) ∈ Nets A
def Fail (A : Multiset ℕ) : Prop := (∀ c ∈ A, Valid c) ∧ SumZ A ∧ ¬ Good A
/-- a failing array with the fewest columns -/
def Min (A : Multiset ℕ) : Prop := Fail A ∧ ∀ B, Fail B → A.card ≤ B.card
/-- `G` is contained in no smallest failing array -/
def Ref (G : List ℕ) : Prop := ∀ A, Min A → ¬ (G : Multiset ℕ) ≤ A

theorem colSum_eq (c : ℕ) : colSum c = ∑ k ∈ Finset.range 8, sgn c k := by
  simp [colSum, rows, Finset.sum_range_succ]; ring

theorem sgn_cases (c i : ℕ) : sgn c i = 1 ∨ sgn c i = -1 := by
  unfold sgn; split <;> simp

/-! ### Algebra -/

theorem Nets_add (A B : Multiset ℕ) : Nets (A + B) = Nets A + Nets B := by
  simp [Nets]
theorem Nets_cons (c : ℕ) (A : Multiset ℕ) : Nets (c ::ₘ A) = nets c + Nets A := by
  simp [Nets]
theorem Good_zero : Good 0 := by simp [Good, Nets]
theorem Good_add {A B : Multiset ℕ} (hA : Good A) (hB : Good B) : Good (A + B) := by
  unfold Good; rw [Nets_add]
  exact Set.mem_add.2 ⟨0, hA, 0, hB, by simp⟩
theorem SumZ_add {A B : Multiset ℕ} (hA : SumZ A) (hAB : SumZ (A + B)) : SumZ B := by
  intro i hi
  have := hAB i hi
  rw [Multiset.map_add, Multiset.sum_add, hA i hi, zero_add] at this
  exact this

/-! ### Symmetry -/

/-- `g` relabels the rows by `σ` (which fixes the auxiliary row) and multiplies all signs by `s` -/
structure Sym (g : ℕ → ℕ) (σ : Equiv.Perm ℕ) (s : ℤ) : Prop where
  sign : s = 1 ∨ s = -1
  sgn : ∀ c, ∀ i < 8, sgn (g c) i = s * sgn c (σ i)
  lt : ∀ i < 8, σ i < 8
  fix : ∀ i, 8 ≤ i → σ i = i
  bound : ∀ c < 256, g c < 256

theorem Sym.colSum {g σ s} (h : Sym g σ s) (c : ℕ) :
    ∑ k ∈ Finset.range 8, D8.sgn (g c) k = s * ∑ k ∈ Finset.range 8, D8.sgn c k := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.2 (h.lt i (Finset.mem_range.1 hi))
  · intro a _ b _ hab; exact σ.injective hab
  · intro b hb
    refine ⟨σ.symm b, ?_, by simp⟩
    by_contra hcon
    have h1 := h.fix (σ.symm b) (by simpa using hcon)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1] at hcon
    exact hcon hb
  · intro i hi; exact h.sgn c i (Finset.mem_range.1 hi)

theorem Sym.need {g σ s} (h : Sym g σ s) (c i : ℕ) : need (g c) i = s * need c (σ i) := by
  unfold D8.need
  by_cases hi : i < 8
  · simp only [hi, h.lt i hi, ite_true]; exact h.sgn c i hi
  · rw [h.fix i (by omega)]
    simp only [hi, ite_false]
    split
    · rw [h.colSum]; ring
    · simp

theorem Sym.valid {g σ s} (h : Sym g σ s) {c : ℕ} (hc : Valid c) : Valid (g c) := by
  unfold Valid isValid at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, colSum_eq] at *
  refine ⟨h.bound c hc.1, ?_⟩
  rw [h.colSum]
  rcases h.sign with rfl | rfl <;> omega

/-- transport of nets back along a symmetry -/
def back (σ : Equiv.Perm ℕ) (s : ℤ) : Net →+ Net where
  toFun N := fun a b => s * N (σ.symm a) (σ.symm b)
  map_zero' := by funext a b; simp
  map_add' M N := by funext a b; simp [mul_add]

theorem Sym.nets {g σ s} (h : Sym g σ s) {c : ℕ} {N : Net} (hN : N ∈ nets (g c)) :
    back σ s N ∈ D8.nets c := by
  obtain ⟨E, hE, rfl⟩ := hN
  have inj : Function.Injective (fun e : ℕ × ℕ => (σ e.1, σ e.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab; simpa using hab
  have injs : Function.Injective (fun e : ℕ × ℕ => (σ e.2, σ e.1)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hab
    simp [hab.1, hab.2]
  have hc1 : ∀ i, (E.map (fun e : ℕ × ℕ => σ e.1)).count i = (E.map Prod.fst).count (σ.symm i) := by
    intro i
    have := Multiset.count_map_eq_count' σ (E.map Prod.fst) σ.injective (σ.symm i)
    simpa [Multiset.map_map, Function.comp_def] using this
  have hc2 : ∀ i, (E.map (fun e : ℕ × ℕ => σ e.2)).count i = (E.map Prod.snd).count (σ.symm i) := by
    intro i
    have := Multiset.count_map_eq_count' σ (E.map Prod.snd) σ.injective (σ.symm i)
    simpa [Multiset.map_map, Function.comp_def] using this
  have hn : ∀ i, D8.need (g c) (σ.symm i) = s * D8.need c i := by
    intro i; rw [h.need]; simp
  rcases h.sign with rfl | rfl
  · refine ⟨E.map (fun e => (σ e.1, σ e.2)), ?_, ?_⟩
    · intro i
      simp only [Multiset.map_map, Function.comp_def]
      rw [hc1, hc2, (hE _).1, (hE _).2, hn]; simp
    · funext a b
      have h1 := Multiset.count_map_eq_count' _ E inj (σ.symm a, σ.symm b)
      have h2 := Multiset.count_map_eq_count' _ E inj (σ.symm b, σ.symm a)
      simp only [Equiv.apply_symm_apply] at h1 h2
      simp [net, back, h1, h2]
  · refine ⟨E.map (fun e => (σ e.2, σ e.1)), ?_, ?_⟩
    · intro i
      simp only [Multiset.map_map, Function.comp_def]
      rw [hc1, hc2, (hE _).1, (hE _).2, hn]; simp
    · funext a b
      have h1 := Multiset.count_map_eq_count' _ E injs (σ.symm b, σ.symm a)
      have h2 := Multiset.count_map_eq_count' _ E injs (σ.symm a, σ.symm b)
      simp only [Equiv.apply_symm_apply] at h1 h2
      simp [net, back, h1, h2]

theorem Sym.Nets {g σ s} (h : Sym g σ s) (A : Multiset ℕ) :
    ∀ N ∈ Nets (A.map g), back σ s N ∈ D8.Nets A := by
  induction A using Multiset.induction with
  | empty => intro N hN; simp only [D8.Nets, Multiset.map_zero, Multiset.sum_zero, Set.mem_zero] at *; simp [hN]
  | cons c A ih =>
    intro N hN
    rw [Multiset.map_cons, Nets_cons] at hN
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.1 hN
    rw [Nets_cons, map_add]
    exact Set.add_mem_add (h.nets hx) (ih y hy)

theorem Sym.sumZ {g σ s} (h : Sym g σ s) {A : Multiset ℕ} (hA : SumZ A) : SumZ (A.map g) := by
  intro i hi
  rw [Multiset.map_map]
  have : (A.map ((fun x => D8.sgn x i) ∘ g)) = A.map (fun c => s * D8.sgn c (σ i)) :=
    Multiset.map_congr rfl fun c _ => h.sgn c i hi
  rw [this, Multiset.sum_map_mul_left, hA _ (h.lt i hi), mul_zero]

theorem Sym.min {g σ s} (h : Sym g σ s) {A : Multiset ℕ} (hA : Min A) : Min (A.map g) := by
  refine ⟨⟨?_, h.sumZ hA.1.2.1, fun hG => hA.1.2.2 ?_⟩, fun B hB => ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
    exact h.valid (hA.1.1 d hd)
  · have := h.Nets A 0 hG
    simpa [Good] using this
  · rw [Multiset.card_map]; exact hA.2 B hB

/-! ### Rules for a smallest failing array -/

theorem exists_min (h : ∃ A, Fail A) : ∃ A, Min A := by
  classical
  have h' : ∃ n, ∃ A, Fail A ∧ A.card = n := by obtain ⟨A, hA⟩ := h; exact ⟨_, A, hA, rfl⟩
  obtain ⟨A, hA, hc⟩ := Nat.find_spec h'
  exact ⟨A, hA, fun B hB => hc ▸ Nat.find_min' h' ⟨B, hB, rfl⟩⟩

theorem Min.good {A B : Multiset ℕ} (hA : Min A) (hv : ∀ c ∈ B, Valid c) (hs : SumZ B)
    (hc : B.card < A.card) : Good B := by
  by_contra h
  exact absurd (hA.2 B ⟨hv, hs, h⟩) (by omega)

/-- rule F: no solvable nonempty zero-sum part -/
theorem Min.no_solved {A G : Multiset ℕ} (hA : Min A) (hG : G ≤ A) (h0 : G ≠ 0) (hz : SumZ G)
    (hg : Good G) : False := by
  obtain ⟨B, rfl⟩ := Multiset.le_iff_exists_add.1 hG
  refine hA.1.2.2 (Good_add hg (hA.good (fun c hc => hA.1.1 c (Multiset.mem_add.2 (Or.inr hc)))
    (SumZ_add hz hA.1.2.1) ?_))
  have := Multiset.card_pos.2 h0
  rw [Multiset.card_add]; omega

/-- rule Z: no proper nonempty zero-sum part -/
theorem Min.no_zero {A G : Multiset ℕ} (hA : Min A) (hG : G ≤ A) (h0 : G ≠ 0) (hz : SumZ G)
    (hc : G.card < A.card) : False :=
  hA.no_solved hG h0 hz (hA.good (fun c h => hA.1.1 c (Multiset.mem_of_le hG h)) hz hc)

/-- rule R: no part of more than one column can be replaced by one column -/
theorem Min.no_replace {A G : Multiset ℕ} {t : ℕ} (hA : Min A) (hG : G ≤ A) (hc : 1 < G.card)
    (ht : Valid t) (hs : ∀ i < 8, (G.map (sgn · i)).sum = sgn t i) (hn : nets t ⊆ Nets G) : False := by
  obtain ⟨B, rfl⟩ := Multiset.le_iff_exists_add.1 hG
  have hgood : Good (t ::ₘ B) := by
    refine hA.good ?_ ?_ ?_
    · intro c hcm
      rcases Multiset.mem_cons.1 hcm with rfl | h
      · exact ht
      · exact hA.1.1 c (Multiset.mem_add.2 (Or.inr h))
    · intro i hi
      have := hA.1.2.1 i hi
      rw [Multiset.map_add, Multiset.sum_add, hs i hi] at this
      rw [Multiset.map_cons, Multiset.sum_cons]; exact this
    · rw [Multiset.card_add, Multiset.card_cons]; omega
  refine hA.1.2.2 ?_
  unfold Good at *
  rw [Nets_cons] at hgood
  rw [Nets_add]
  exact Set.add_subset_add_right hn hgood

/-- rule S: if an additive weight is positive on a part, some remaining column has negative weight -/
theorem exists_neg {A : Multiset ℕ} {h : Multiset ℕ} (hle : h ≤ A) (w : ℕ → ℤ)
    (hA : (A.map w).sum = 0) (hh : 0 < (h.map w).sum) : ∃ v ∈ A - h, w v < 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : 0 ≤ ((A - h).map w).sum := Multiset.sum_nonneg (by
    intro x hx; obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx; exact hcon c hc)
  have h2 : (A.map w).sum = (h.map w).sum + ((A - h).map w).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add, add_tsub_cancel_of_le hle]
  omega

/-- the core statement, for arrays given as multisets of columns -/
def Core : Prop := ∀ A : Multiset ℕ, (∀ c ∈ A, Valid c) → SumZ A → Good A

theorem core_of_no_min (h : ∀ A, ¬ Min A) : Core := by
  intro A hv hs
  by_contra hg
  obtain ⟨B, hB⟩ := exists_min ⟨A, hv, hs, hg⟩
  exact h B hB

end D8
