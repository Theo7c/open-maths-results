import SwitchQ.Defs

/-! # Bipartite multigraphs: edge colouring, halving, and degree-constrained selection

Everything is derived from Hall's theorem. -/

open Finset

namespace SwitchQ

section edges
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

omit [DecidableEq ι] [Fintype V] in
lemma card_fibre_sum (l : ι → V) (k : ℕ) (h : ∀ v, #{i | l i = v} = k) (S : Finset V) :
    #{i | l i ∈ S} = k * #S := by
  classical
  have : ({i | l i ∈ S} : Finset ι) = S.biUnion fun v => {i | l i = v} := by
    ext i; simp
  rw [this, card_biUnion]
  · simp [h, mul_comm]
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun i hi hj => hab ?_
    simp at hi hj; rw [← hi, hj]

lemma konig_regular (k : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l r : ι → V),
    (∀ v, #{i | l i = v} = k) → (∀ v, #{i | r i = v} = k) →
    ∃ c : ι → Fin k, ∀ i j, c i = c j → (l i = l j ∨ r i = r j) → i = j := by
  induction k with
  | zero =>
    intro ι _ _ l r hl _
    have : IsEmpty ι := ⟨fun i => by
      have := hl (l i)
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ i) rfl⟩
    exact ⟨fun i => (this.false i).elim, fun i => (this.false i).elim⟩
  | succ k ih =>
    intro ι _ _ l r hl hr
    have hall : ∀ S : Finset V, #S ≤ #(S.biUnion fun v => ({i | l i = v} : Finset ι).image r) := by
      intro S
      have h1 := card_fibre_sum l (k+1) hl S
      have h2 := card_fibre_sum r (k+1) hr (S.biUnion fun v => ({i | l i = v} : Finset ι).image r)
      have h3 : #{i | l i ∈ S} ≤
          #{i | r i ∈ S.biUnion fun v => ({i | l i = v} : Finset ι).image r} := by
        refine card_le_card fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image] at hi ⊢
        exact ⟨l i, hi, i, rfl, rfl⟩
      rw [h1, h2] at h3
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    have : ∀ v, ∃ i, l i = v ∧ r i = f v := by
      intro v; have := hft v; simpa using this
    choose g hg1 hg2 using this
    have hfs : Function.Surjective f := Finite.surjective_of_injective hf
    let ι' := {i : ι // i ∉ Set.range g}
    classical
    have key : ∀ (q : ι → V) (v : V) (i0 : ι), (∀ i, q i = v → (i ∈ Set.range g ↔ i = i0)) →
        q i0 = v → #{i | q i = v} = k + 1 → #{i : ι' | q i.1 = v} = k := by
      intro q v i0 h1 h2 h3
      have : (({i : ι' | q i.1 = v} : Finset ι').map ⟨Subtype.val, Subtype.val_injective⟩) =
          ({i | q i = v} : Finset ι).erase i0 := by
        ext i
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_erase]
        constructor
        · rintro ⟨⟨j, hj⟩, h, rfl⟩
          exact ⟨fun e => hj ((h1 j h).2 e), h⟩
        · rintro ⟨h, h'⟩
          exact ⟨⟨i, fun e => h ((h1 i h').1 e)⟩, h', rfl⟩
      rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, this, card_erase_of_mem (by simp [h2]), h3]
      rfl
    obtain ⟨c, hc⟩ := ih ι' (fun i => l i.1) (fun i => r i.1)
      (fun v => key l v (g v) (fun i hi => by
        constructor
        · rintro ⟨w, rfl⟩; rw [hg1] at hi; rw [hi]
        · rintro rfl; exact ⟨v, rfl⟩) (hg1 v) (hl v))
      (fun v => by
        obtain ⟨w, rfl⟩ := hfs v
        exact key r (f w) (g w) (fun i hi => by
          constructor
          · rintro ⟨u, rfl⟩; rw [hg2] at hi; rw [hf hi]
          · rintro rfl; exact ⟨w, rfl⟩) (hg2 w) (hr _))
    refine ⟨fun i => if h : i ∈ Set.range g then Fin.last k else (c ⟨i, h⟩).castSucc, ?_⟩
    intro i j hij hlr
    by_cases hi : i ∈ Set.range g <;> by_cases hj : j ∈ Set.range g
    · obtain ⟨u, rfl⟩ := hi
      obtain ⟨w, rfl⟩ := hj
      rcases hlr with h | h
      · rw [hg1, hg1] at h; rw [h]
      · rw [hg2, hg2] at h; rw [hf h]
    · simp only [hi, hj, dite_true, dite_false] at hij
      exact absurd hij.symm (Fin.castSucc_lt_last _).ne
    · simp only [hi, hj, dite_true, dite_false] at hij
      exact absurd hij (Fin.castSucc_lt_last _).ne
    · simp only [hi, hj, dite_false] at hij
      have := hc ⟨i, hi⟩ ⟨j, hj⟩ (Fin.castSucc_injective _ hij) hlr
      exact congrArg Subtype.val this

omit [DecidableEq ι] in
lemma card_filter_sum {κ : Type} [Fintype κ] (p : ι ⊕ κ → Prop) [DecidablePred p] :
    #{x | p x} = #{i | p (.inl i)} + #{i | p (.inr i)} := by
  simp only [card_filter, Fintype.sum_sum_type]

/-- König's edge-colouring theorem for bipartite multigraphs. -/
theorem konig {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (l : ι → L) (r : ι → R) (k : ℕ)
    (hl : ∀ v, #{i | l i = v} ≤ k) (hr : ∀ v, #{i | r i = v} ≤ k) :
    ∃ c : ι → Fin k, ∀ i j, c i = c j → (l i = l j ∨ r i = r j) → i = j := by
  classical
  let d : L ⊕ R → ℕ := Sum.elim (fun v => #{i | l i = v}) (fun v => #{i | r i = v})
  let l' : (ι ⊕ ι) ⊕ (Σ v : L ⊕ R, Fin (k - d v)) → L ⊕ R :=
    Sum.elim (Sum.elim (fun i => .inl (l i)) (fun i => .inr (r i))) (fun s => s.1)
  let r' : (ι ⊕ ι) ⊕ (Σ v : L ⊕ R, Fin (k - d v)) → L ⊕ R :=
    Sum.elim (Sum.elim (fun i => .inr (r i)) (fun i => .inl (l i))) (fun s => s.1)
  have hs : ∀ v [DecidablePred fun s : (Σ v : L ⊕ R, Fin (k - d v)) => s.1 = v],
      #{s : (Σ v : L ⊕ R, Fin (k - d v)) | s.1 = v} = k - d v := by
    intro v _
    have : ({s : (Σ v : L ⊕ R, Fin (k - d v)) | s.1 = v} : Finset _) =
        (univ : Finset (Fin (k - d v))).map ⟨Sigma.mk v, sigma_mk_injective⟩ := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl; exact ⟨b, rfl⟩
      · rintro ⟨x, hx⟩; exact (congrArg Sigma.fst hx).symm
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h1 : ∀ v, #{i | l' i = v} = k := by
    rintro (v | v)
    · have h3 := hl v
      have hd : d (.inl v) = #{i | l i = v} := rfl
      rw [card_filter_sum, card_filter_sum]
      change #{i | l' (.inl (.inl i)) = .inl v} + #{i | l' (.inl (.inr i)) = .inl v} +
        #{s : (Σ v : L ⊕ R, Fin (k - d v)) | s.1 = .inl v} = k
      rw [hs (.inl v)]
      simp only [l', Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq, filter_false,
        card_empty]
      omega
    · have h3 := hr v
      have hd : d (.inr v) = #{i | r i = v} := rfl
      rw [card_filter_sum, card_filter_sum]
      change #{i | l' (.inl (.inl i)) = .inr v} + #{i | l' (.inl (.inr i)) = .inr v} +
        #{s : (Σ v : L ⊕ R, Fin (k - d v)) | s.1 = .inr v} = k
      rw [hs (.inr v)]
      simp only [l', Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, filter_false,
        card_empty]
      omega
  have h2 : ∀ v, #{i | r' i = v} = k := by
    rintro (v | v)
    · have h3 := hl v
      have hd : d (.inl v) = #{i | l i = v} := rfl
      rw [card_filter_sum, card_filter_sum]
      change #{i | r' (.inl (.inl i)) = .inl v} + #{i | r' (.inl (.inr i)) = .inl v} +
        #{s : (Σ v : L ⊕ R, Fin (k - d v)) | s.1 = .inl v} = k
      rw [hs (.inl v)]
      simp only [r', Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq, filter_false,
        card_empty]
      omega
    · have h3 := hr v
      have hd : d (.inr v) = #{i | r i = v} := rfl
      rw [card_filter_sum, card_filter_sum]
      change #{i | r' (.inl (.inl i)) = .inr v} + #{i | r' (.inl (.inr i)) = .inr v} +
        #{s : (Σ v : L ⊕ R, Fin (k - d v)) | s.1 = .inr v} = k
      rw [hs (.inr v)]
      simp only [r', Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, filter_false,
        card_empty]
      omega
  obtain ⟨c, hc⟩ := konig_regular k _ l' r' h1 h2
  refine ⟨fun i => c (.inl (.inl i)), fun i j h hh => ?_⟩
  have := hc (.inl (.inl i)) (.inl (.inl j)) h (by
    rcases hh with h | h
    · left; simp [l', h]
    · right; simp [r', h])
  simpa using this

/-- Position of an edge inside its fibre. -/
noncomputable def pos {V : Type} [DecidableEq V] (l : ι → V) (i : ι) : ℕ :=
  #{j | l j = l i ∧ Fintype.equivFin ι j < Fintype.equivFin ι i}

omit [DecidableEq ι] [Fintype V] in
lemma pos_inj (l : ι → V) {i j : ι} (h : l i = l j) (hp : pos l i = pos l j) : i = j := by
  by_contra hne
  have hne' : Fintype.equivFin ι i ≠ Fintype.equivFin ι j := fun e => hne ((Fintype.equivFin ι).injective e)
  have aux : ∀ a b : ι, l a = l b → Fintype.equivFin ι a < Fintype.equivFin ι b → pos l a < pos l b := by
    intro a b hab hlt
    refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hab, hx.2.trans hlt⟩
    · have := @hs a (by simp [hab, hlt])
      simp at this
  rcases lt_or_gt_of_ne hne' with h' | h'
  · exact (aux i j h h').ne hp
  · exact (aux j i h.symm h').ne hp.symm

omit [DecidableEq ι] [Fintype V] in
lemma pos_lt (l : ι → V) (i : ι) : pos l i < #{j | l j = l i} := by
  refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.1
  · have := @hs i (by simp)
    simp at this

/-- Euler splitting: a bipartite multigraph splits into two halves whose degrees are half the
original ones, rounded up. -/
theorem halve {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (l : ι → L) (r : ι → R) :
    ∃ c : ι → Fin 2, (∀ b v, 2 * #{i | l i = v ∧ c i = b} ≤ #{i | l i = v} + 1) ∧
      (∀ b v, 2 * #{i | r i = v ∧ c i = b} ≤ #{i | r i = v} + 1) := by
  classical
  have fib : ∀ {V : Type} [DecidableEq V] (l : ι → V) (p : V × Fin (Fintype.card ι + 1)),
      #{i | (l i, (⟨pos l i / 2 % (Fintype.card ι + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (Fintype.card ι + 1))) = p} ≤ 2 := by
    intro V _ l p
    have hsmall : ∀ i, pos l i / 2 % (Fintype.card ι + 1) = pos l i / 2 := by
      intro i
      refine Nat.mod_eq_of_lt ?_
      have := pos_lt l i
      have h2 : #{j | l j = l i} ≤ Fintype.card ι := card_le_univ _
      omega
    have : #(({i | (l i, (⟨pos l i / 2 % (Fintype.card ι + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (Fintype.card ι + 1))) = p} : Finset ι)) ≤ #({2 * p.2.1, 2 * p.2.1 + 1} : Finset ℕ) := by
      refine card_le_card_of_injOn (pos l) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
        have h1 := congrArg (fun q => q.2.1) hi
        simp only [hsmall] at h1
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · intro i hi j hj hij
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        exact pos_inj l ((congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm) hij
    exact this.trans card_le_two
  obtain ⟨c, hc⟩ := konig (fun i => (l i, (⟨pos l i / 2 % (Fintype.card ι + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (Fintype.card ι + 1)))) (fun i => (r i, (⟨pos r i / 2 % (Fintype.card ι + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (Fintype.card ι + 1)))) 2 (fib l) (fib r)
  have fin : ∀ {V : Type} [DecidableEq V] (l : ι → V),
      (∀ i j, c i = c j → l i = l j → pos l i / 2 = pos l j / 2 → i = j) →
      ∀ b v, 2 * #{i | l i = v ∧ c i = b} ≤ #{i | l i = v} + 1 := by
    intro V _ l h b v
    have : #{i | l i = v ∧ c i = b} ≤ #(range ((#{i | l i = v} + 1) / 2)) := by
      refine card_le_card_of_injOn (fun i => pos l i / 2) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
        have := pos_lt l i
        rw [hi.1] at this
        simp only [coe_range, Set.mem_Iio]
        omega
      · intro i hi j hj hij
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        exact h i j (hi.2.trans hj.2.symm) (hi.1.trans hj.1.symm) hij
    rw [card_range] at this
    omega
  refine ⟨c, fin l fun i j h1 h2 h3 => hc i j h1 (Or.inl ?_), fin r fun i j h1 h2 h3 => hc i j h1 (Or.inr ?_)⟩
  · simp only [h2, h3]
  · simp only [h2, h3]

end edges

/-! ## Matrix forms -/

variable {n : ℕ}

/-- Row and column sums. Ports are `Fin n ⊕ Fin n`: inputs on the left, outputs on the right. -/
def deg {M : Type} [AddCommMonoid M] (x : E n → M) : Fin n ⊕ Fin n → M :=
  Sum.elim (fun i => ∑ j, x (i, j)) (fun j => ∑ i, x (i, j))

abbrev Pk (U : E n → ℕ) := Σ e : E n, Fin (U e)

lemma card_pk (U : E n → ℕ) (p : E n → Prop) [DecidablePred p] :
    #{i : Pk U | p i.1} = ∑ e with p e, U e := by
  classical
  have : ({i : Pk U | p i.1} : Finset _) = ({e | p e} : Finset (E n)).sigma fun e => univ := by
    ext ⟨a, b⟩; simp
  rw [this, card_sigma]; simp

lemma sum_fst {M : Type} [AddCommMonoid M] (U : E n → M) (v : Fin n) : ∑ e with e.1 = v, U e = ∑ j, U (v, j) := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp only
  rw [sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma sum_snd {M : Type} [AddCommMonoid M] (U : E n → M) (v : Fin n) : ∑ e with e.2 = v, U e = ∑ i, U (i, v) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- A nonnegative integer matrix with row and column sums at most `D` is a sum of `D` matchings. -/
theorem konig_matrix (U : E n → ℕ) (D : ℕ) (h : ∀ v, deg U v ≤ D) :
    ∃ M : Fin D → Finset (E n), (∀ d, IsMatching (M d)) ∧ ∀ e, #{d | e ∈ M d} = U e := by
  classical
  obtain ⟨c, hc⟩ := konig (ι := Pk U) (fun i => i.1.1) (fun i => i.1.2) D
    (fun v => by rw [card_pk U (fun e => e.1 = v), sum_fst]; exact h (.inl v))
    (fun v => by rw [card_pk U (fun e => e.2 = v), sum_snd]; exact h (.inr v))
  refine ⟨fun d => ({i | c i = d} : Finset (Pk U)).image Sigma.fst, ?_, ?_⟩
  · intro d e he e' he' hee
    simp only [mem_image, mem_filter, mem_univ, true_and] at he he'
    obtain ⟨i, hi, rfl⟩ := he
    obtain ⟨j, hj, rfl⟩ := he'
    rw [hc i j (hi.trans hj.symm) hee]
  · intro e
    have : ({d | e ∈ ({i | c i = d} : Finset (Pk U)).image Sigma.fst} : Finset (Fin D)) =
        (univ : Finset (Fin (U e))).image fun k => c ⟨e, k⟩ := by
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨⟨a, b⟩, h1, rfl⟩; exact ⟨b, h1⟩
      · rintro ⟨k, hk⟩; exact ⟨⟨e, k⟩, hk, rfl⟩
    rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
    intro k k' hk
    have := hc ⟨e, k⟩ ⟨e, k'⟩ hk (Or.inl rfl)
    simpa using this

theorem halve_matrix (U : E n → ℕ) :
    ∃ H : E n → ℕ, (∀ e, H e ≤ U e) ∧ (∀ v, 2 * deg H v ≤ deg U v + 1) ∧
      ∀ v, 2 * deg (fun e => U e - H e) v ≤ deg U v + 1 := by
  classical
  obtain ⟨c, h1, h2⟩ := halve (ι := Pk U) (fun i => i.1.1) (fun i => i.1.2)
  have cnt : ∀ (b : Fin 2) (p : E n → Prop) [DecidablePred p],
      #{i : Pk U | p i.1 ∧ c i = b} = ∑ e with p e, #{k : Fin (U e) | c ⟨e, k⟩ = b} := by
    intro b p _
    have : ({i : Pk U | p i.1 ∧ c i = b} : Finset _) =
        ({e | p e} : Finset (E n)).sigma fun e => {k : Fin (U e) | c ⟨e, k⟩ = b} := by
      ext ⟨a, b⟩; simp
    rw [this, card_sigma]
  have split : ∀ e, U e - #{k : Fin (U e) | c ⟨e, k⟩ = 0} = #{k : Fin (U e) | c ⟨e, k⟩ = 1} := by
    intro e
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (U e)))) (fun k => c ⟨e, k⟩ = 0)
    rw [card_univ, Fintype.card_fin] at this
    have h : ({k : Fin (U e) | ¬ c ⟨e, k⟩ = 0} : Finset _) = ({k : Fin (U e) | c ⟨e, k⟩ = 1} : Finset _) := by
      ext k; simp only [mem_filter, mem_univ, true_and]; omega
    rw [h] at this; omega
  refine ⟨fun e => #{k : Fin (U e) | c ⟨e, k⟩ = 0}, fun e => ?_, ?_, ?_⟩
  · exact (card_le_univ _).trans (by simp)
  · rintro (v | v)
    · have := h1 0 v
      rw [cnt 0 (fun e => e.1 = v), card_pk U (fun e => e.1 = v), sum_fst, sum_fst] at this
      exact this
    · have := h2 0 v
      rw [cnt 0 (fun e => e.2 = v), card_pk U (fun e => e.2 = v), sum_snd, sum_snd] at this
      exact this
  · simp_rw [split]
    rintro (v | v)
    · have := h1 1 v
      rw [cnt 1 (fun e => e.1 = v), card_pk U (fun e => e.1 = v), sum_fst, sum_fst] at this
      exact this
    · have := h2 1 v
      rw [cnt 1 (fun e => e.2 = v), card_pk U (fun e => e.2 = v), sum_snd, sum_snd] at this
      exact this

/-- Degree-constrained selection (the max-flow min-cut step). If every cut condition holds up to
`d`, some submatrix of `G` meets the degree bounds and misses at most `d` packets. -/
theorem select_exists (G : E n → ℕ) (f : Fin n ⊕ Fin n → ℕ) (d : ℕ)
    (h : ∀ X W : Finset (Fin n), ∑ i ∈ X, f (.inl i) ≤
      ∑ j ∈ W, f (.inr j) + ∑ e with e.1 ∈ X ∧ e.2 ∉ W, G e + d) :
    ∃ σ : E n → ℕ, (∀ e, σ e ≤ G e) ∧ (∀ v, deg σ v ≤ f v) ∧
      ∑ i, f (.inl i) ≤ ∑ e, σ e + d := by
  classical
  let A := Σ i : Fin n, Fin (f (.inl i))
  let B := Σ j : Fin n, Fin (f (.inr j))
  let rel : A ⊕ Pk G → (Pk G ⊕ B) ⊕ Fin d → Prop := fun a b => match a, b with
    | .inl a, .inl (.inl p) => p.1.1 = a.1
    | .inl _, .inl (.inr _) => False
    | .inl _, .inr _ => True
    | .inr q, .inl (.inl p) => p = q
    | .inr q, .inl (.inr b) => q.1.2 = b.1
    | .inr _, .inr _ => False
  have hall : ∀ T : Finset (A ⊕ Pk G), #T ≤ #{b | ∃ a ∈ T, rel a b} := by
    intro T
    let TA := T.toLeft
    let TB := T.toRight
    have hT : #T = #TA + #TB := (card_toLeft_add_card_toRight (u := T)).symm
    let X := TA.image Sigma.fst
    let W := TB.image fun q => q.1.2
    have hTA : #TA ≤ ∑ i ∈ X, f (.inl i) := by
      have : TA ⊆ X.sigma fun i => univ := by
        intro a ha; exact mem_sigma.2 ⟨mem_image_of_mem _ ha, mem_univ _⟩
      refine (card_le_card this).trans ?_
      rw [card_sigma]; simp
    let R1 : Finset (Pk G) := TB ∪ ({p : Pk G | p.1.1 ∈ X ∧ p.1.2 ∉ W} : Finset (Pk G))
    let R2 : Finset B := W.sigma fun j => univ
    have hR1 : #R1 = #TB + ∑ e with e.1 ∈ X ∧ e.2 ∉ W, G e := by
      rw [card_union_of_disjoint, card_pk G (fun e => e.1 ∈ X ∧ e.2 ∉ W)]
      refine Finset.disjoint_left.2 fun p hp hq => ?_
      simp only [mem_filter, mem_univ, true_and] at hq
      exact hq.2 (mem_image_of_mem _ hp)
    have hR2 : #R2 = ∑ j ∈ W, f (.inr j) := by
      rw [card_sigma]; simp
    have hsub1 : (R1.disjSum R2).disjSum (∅ : Finset (Fin d)) ⊆
        ({b | ∃ a ∈ T, rel a b} : Finset _) := by
      intro b hb
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases b with (p | b) | x
      · have hb := inl_mem_disjSum.1 (inl_mem_disjSum.1 hb)
        rcases mem_union.1 hb with hp | hp
        · exact ⟨.inr p, by simpa [TB] using hp, rfl⟩
        · simp only [mem_filter, mem_univ, true_and] at hp
          obtain ⟨a, ha, hax⟩ := mem_image.1 hp.1
          exact ⟨.inl a, by simpa [TA] using ha, hax.symm⟩
      · have hb := inr_mem_disjSum.1 (inl_mem_disjSum.1 hb)
        have := (mem_sigma.1 hb).1
        obtain ⟨q, hq, hqb⟩ := mem_image.1 this
        exact ⟨.inr q, by simpa [TB] using hq, hqb⟩
      · simp at hb
    by_cases hne : TA.Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have hsub2 : (R1.disjSum R2).disjSum (univ : Finset (Fin d)) ⊆
          ({b | ∃ a ∈ T, rel a b} : Finset _) := by
        intro b hb
        rcases b with b | x
        · exact hsub1 (by simpa using hb)
        · rw [mem_filter]
          exact ⟨mem_univ _, .inl a0, by simpa [TA] using ha0, trivial⟩
      refine le_trans ?_ (card_le_card hsub2)
      rw [card_disjSum, card_disjSum, hR1, hR2, card_univ, Fintype.card_fin, hT]
      have := h X W
      omega
    · rw [not_nonempty_iff_eq_empty] at hne
      refine le_trans ?_ (card_le_card hsub1)
      rw [card_disjSum, card_disjSum, hR1, hT, hne]
      simp only [card_empty]
      omega
  obtain ⟨g, hg, hrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).1 hall
  -- a packet is selected if it is matched to a copy of its output
  let sel : Pk G → Prop := fun q => ∃ b : B, g (.inr q) = .inl (.inr b)
  have hsel : ∀ q, ¬ sel q → g (.inr q) = .inl (.inl q) := by
    intro q hq
    have := hrel (.inr q)
    rcases hh : g (.inr q) with (p | b) | x
    · rw [hh] at this; rw [show p = q from this]
    · exact absurd ⟨b, hh⟩ hq
    · rw [hh] at this; exact this.elim
  have hsum : ∀ (p : E n → Prop) [DecidablePred p],
      ∑ e with p e, #{k : Fin (G e) | sel ⟨e, k⟩} = #{q : Pk G | p q.1 ∧ sel q} := by
    intro p _
    have : ({i : Pk G | p i.1 ∧ sel i} : Finset _) =
        ({e | p e} : Finset (E n)).sigma fun e => {k : Fin (G e) | sel ⟨e, k⟩} := by
      ext ⟨a, b⟩; simp
    rw [this, card_sigma]
  -- which left slots go to packets
  have hslot : ∀ a : A, (∃ x, g (.inl a) = .inr x) ∨
      ∃ p, g (.inl a) = .inl (.inl p) ∧ p.1.1 = a.1 ∧ sel p := by
    intro a
    have := hrel (.inl a)
    rcases hh : g (.inl a) with (p | b) | x
    · rw [hh] at this
      refine Or.inr ⟨p, rfl, this, ?_⟩
      by_contra hs
      have := hg (hh.trans (hsel p hs).symm)
      simp at this
    · rw [hh] at this; exact this.elim
    · exact Or.inl ⟨x, rfl⟩
  -- Choose the selected packets that are actually hit by left slots
  let hit : Pk G → Prop := fun q => ∃ a : A, g (.inl a) = .inl (.inl q)
  have hhs : ∀ q, hit q → sel q := by
    rintro q ⟨a, ha⟩
    rcases hslot a with ⟨x, hx⟩ | ⟨p, hp, _, hs⟩
    · rw [hx] at ha; cases ha
    · rw [hp] at ha; simp only [Sum.inl.injEq] at ha; rwa [← ha]
  have hsum' : ∀ (p : E n → Prop) [DecidablePred p],
      ∑ e with p e, #{k : Fin (G e) | hit ⟨e, k⟩} = #{q : Pk G | p q.1 ∧ hit q} := by
    intro p _
    have : ({i : Pk G | p i.1 ∧ hit i} : Finset _) =
        ({e | p e} : Finset (E n)).sigma fun e => {k : Fin (G e) | hit ⟨e, k⟩} := by
      ext ⟨a, b⟩; simp
    rw [this, card_sigma]
  refine ⟨fun e => #{k : Fin (G e) | hit ⟨e, k⟩}, fun e => (card_le_univ _).trans (by simp), ?_, ?_⟩
  · rintro (v | v)
    · refine (((sum_fst (fun e => #{k : Fin (G e) | hit ⟨e, k⟩}) v).symm.trans
        (hsum' (fun e => e.1 = v))).le).trans ?_
      have : ∀ q ∈ ({q : Pk G | q.1.1 = v ∧ hit q} : Finset _), ∃ k : Fin (f (.inl v)),
          g (.inl ⟨v, k⟩) = .inl (.inl q) := by
        intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        obtain ⟨h1, ⟨a, k⟩, ha⟩ := hq
        have := hrel (.inl ⟨a, k⟩)
        rw [ha] at this
        have h2 : a = v := by rw [← h1]; exact this.symm
        subst h2; exact ⟨k, ha⟩
      have h3 : ({q : Pk G | q.1.1 = v ∧ hit q} : Finset _).image
          (fun q => ((.inl (.inl q)) : (Pk G ⊕ B) ⊕ Fin d)) ⊆
          (univ : Finset (Fin (f (.inl v)))).image fun k => g (.inl ⟨v, k⟩) := by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
        obtain ⟨k, hk⟩ := this q hq
        exact mem_image.2 ⟨k, mem_univ _, hk⟩
      have h4 := card_le_card h3
      rw [card_image_of_injective _ (fun q q' h => by simpa using h)] at h4
      exact h4.trans (card_image_le.trans (by simp))
    · refine (((sum_snd (fun e => #{k : Fin (G e) | hit ⟨e, k⟩}) v).symm.trans
        (hsum' (fun e => e.2 = v))).le).trans ?_
      have : ∀ q ∈ ({q : Pk G | q.1.2 = v ∧ hit q} : Finset _), ∃ k : Fin (f (.inr v)),
          g (.inr q) = .inl (.inr ⟨v, k⟩) := by
        intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        obtain ⟨⟨a, k⟩, ha⟩ := hhs q hq.2
        have := hrel (.inr q)
        rw [ha] at this
        have h2 : a = v := by rw [← hq.1]; exact this.symm
        subst h2; exact ⟨k, ha⟩
      calc _ ≤ #((univ : Finset (Fin (f (.inr v)))).image fun k =>
              ((.inl (.inr ⟨v, k⟩)) : (Pk G ⊕ B) ⊕ Fin d)) := by
              refine card_le_card_of_injOn (fun q => g (.inr q)) ?_ ?_
              · intro q hq
                obtain ⟨k, hk⟩ := this q hq
                simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
                exact ⟨k, hk.symm⟩
              · intro q _ q' _ hqq
                simpa using hg hqq
        _ ≤ _ := card_image_le.trans (by simp)
  · have h1 : ∑ i, f (.inl i) = #(univ : Finset A) := by simp [A]
    have h2 : ∑ e, #{k : Fin (G e) | hit ⟨e, k⟩} = #{q : Pk G | hit q} := by
      have := hsum' (fun _ => True)
      simpa using this
    rw [h1, h2]
    have : #((univ : Finset A).map ⟨fun a => g (.inl a), fun a b hab => by simpa using hg hab⟩) ≤
        #((({q : Pk G | hit q} : Finset _).disjSum (∅ : Finset B)).disjSum (univ : Finset (Fin d))) := by
      refine card_le_card fun y hy => ?_
      simp only [mem_map, mem_univ, true_and] at hy
      obtain ⟨a, rfl⟩ := hy
      change g (.inl a) ∈ _
      rcases hslot a with ⟨x, hx⟩ | ⟨p, hp, _, _⟩
      · rw [hx]; simp
      · rw [hp]; simp only [inl_mem_disjSum, mem_filter, mem_univ, true_and]; exact ⟨a, hp⟩
    rw [card_map, card_disjSum, card_disjSum] at this
    simpa using this

end SwitchQ
