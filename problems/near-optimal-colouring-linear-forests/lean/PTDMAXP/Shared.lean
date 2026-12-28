import PTDMAXP.Lines
import PTDMAXP.Path

/-! # Section 1: lines sharing many vertices -/

namespace PTDMAXP
open SimpleGraph Finset PTD
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- The vertices of `R ∩ X` in another member of `𝓡`. -/
noncomputable def Shared (𝓡 : Finset (Finset V)) (X R : Finset V) : Finset V :=
  (R ∩ X).filter fun a => ∃ R' ∈ 𝓡, R' ≠ R ∧ a ∈ R'

def Dl (N r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => Dl N r t + (N * r + 1) + N * r + 1

theorem nbr_card (hF : KF G r) {R : Finset V} (hR : IsLine G R) (p : ℕ → V) (j : ℕ)
    (hp : ∀ i < j, p i ∉ R) : #((range j).biUnion fun i => R.filter (G.Adj (p i))) ≤ j * r := by
  have := card_biUnion_le_card_mul (range j) (fun i => R.filter (G.Adj (p i))) r
    fun i hi => F1 hF hR (hp i (mem_range.1 hi))
  simpa using this

/-- **Lemma 1.** -/
theorem lemma1 (hF : KF G r) {N : ℕ} (hN : 1 ≤ N) (hP : ∀ p, ¬ IndPath G p N) (X : Finset V) :
    ∀ t (P : Finset V), r ≤ #P + t → ∀ 𝓡 : Finset (Finset V), 𝓡.Nonempty →
      (∀ R ∈ 𝓡, IsLine G R ∧ P ⊆ R ∧ Dl N r t ≤ #(Shared 𝓡 X R \ P)) → False := by
  intro t
  induction t with
  | zero =>
    intro P hPr 𝓡 ⟨R, hR⟩ h
    obtain ⟨h1, h2, h3⟩ := h R hR
    obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one h3)
    obtain ⟨ha, haP⟩ := mem_sdiff.1 ha
    obtain ⟨ha, R', hR', hne, haR'⟩ := mem_filter.1 ha
    obtain ⟨h4, h5, -⟩ := h R' hR'
    have h6 := F2 hF h4 h1 hne
    have h7 : insert a P ⊆ R' ∩ R := insert_subset (mem_inter.2 ⟨haR', (mem_inter.1 ha).1⟩)
      (subset_inter h5 h2)
    have := card_le_card h7
    rw [card_insert_of_notMem haP] at this
    omega
  | succ t ih =>
    intro P hPr 𝓡 h𝓡 h
    have main : ∀ j < N, ∃ (p : ℕ → V) (R : Finset V), IndPath G p (j + 1) ∧ R ∈ 𝓡 ∧
        p j ∈ Shared 𝓡 X R \ P ∧ ∀ i < j, p i ∉ R := by
      intro j
      induction j with
      | zero =>
        intro _
        obtain ⟨R, hR⟩ := h𝓡
        obtain ⟨-, -, h3⟩ := h R hR
        obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le (by simp [Dl]) h3)
        exact ⟨fun _ => a, R, indPath_one a, hR, ha, by simp⟩
      | succ j jh =>
        intro hj
        obtain ⟨p, R0, p1, p2, p3, p4⟩ := jh (by omega)
        let Tr : Finset V → Finset V := fun R =>
          (Shared 𝓡 X R \ P).filter fun x => x ≠ p j ∧ ∃ R' ∈ 𝓡, p j ∉ R' ∧ x ∈ R'
        let 𝓦 := 𝓡.filter fun R => p j ∈ R ∧ ∀ i < j, p i ∉ R
        have p3' := mem_sdiff.1 p3
        have hjr : j * r ≤ N * r := Nat.mul_le_mul_right _ (by omega)
        have : ∃ R ∈ 𝓦, N * r + 1 ≤ #(Tr R) := by
          by_contra hno
          push Not at hno
          refine ih (insert (p j) P) (by rw [card_insert_of_notMem p3'.2]; omega) 𝓦
            ⟨R0, mem_filter.2 ⟨p2, (mem_inter.1 (mem_filter.1 p3'.1).1).1, p4⟩⟩ ?_
          intro R hR
          obtain ⟨hR1, hR2, hR3⟩ := mem_filter.1 hR
          obtain ⟨h1, h2, h3⟩ := h R hR1
          refine ⟨h1, insert_subset hR2 h2, ?_⟩
          have hsub : Shared 𝓡 X R \ P ⊆ ((Shared 𝓦 X R \ insert (p j) P) ∪ {p j}) ∪
              (Tr R ∪ (range j).biUnion fun i => R.filter (G.Adj (p i))) := by
            intro x hx
            obtain ⟨hx1, hxP⟩ := mem_sdiff.1 hx
            obtain ⟨hx1, R', hR', hne, hxR'⟩ := mem_filter.1 hx1
            by_cases hxj : x = p j
            · exact mem_union_left _ (mem_union_right _ (by simp [hxj]))
            by_cases hTr : x ∈ Tr R
            · exact mem_union_right _ (mem_union_left _ hTr)
            have hjR' : p j ∈ R' := by
              by_contra hj'
              exact hTr (mem_filter.2 ⟨hx, hxj, R', hR', hj', hxR'⟩)
            by_cases hb : ∀ i < j, p i ∉ R'
            · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2
                ⟨hx1, R', mem_filter.2 ⟨hR', hjR', hb⟩, hne, hxR'⟩, by simp [hxj, hxP]⟩))
            · push Not at hb
              obtain ⟨i, hi, hiR'⟩ := hb
              refine mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 hi,
                mem_filter.2 ⟨(mem_inter.1 hx1).1, (h R' hR').1.1 _ hiR' _ hxR' fun e => ?_⟩⟩))
              exact hR3 i hi (e ▸ (mem_inter.1 hx1).1)
          have c1 := (card_le_card hsub).trans (card_union_le _ _)
          have c2 := card_union_le (Shared 𝓦 X R \ insert (p j) P) {p j}
          have c3 := card_union_le (Tr R) ((range j).biUnion fun i => R.filter (G.Adj (p i)))
          have c4 := nbr_card hF h1 p j hR3
          have c5 := hno R hR
          rw [card_singleton] at c2
          simp only [Dl] at h3
          omega
        obtain ⟨R, hR, hTr⟩ := this
        obtain ⟨hR1, hR2, hR3⟩ := mem_filter.1 hR
        obtain ⟨h1, -, -⟩ := h R hR1
        have : ∃ x ∈ Tr R, ∀ i < j, ¬ G.Adj (p i) x := by
          by_contra hno
          push Not at hno
          have : Tr R ⊆ (range j).biUnion fun i => R.filter (G.Adj (p i)) := by
            intro x hx
            obtain ⟨i, hi, hix⟩ := hno x hx
            exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_filter.2
              ⟨(mem_inter.1 (mem_filter.1 (mem_sdiff.1 (mem_filter.1 hx).1).1).1).1, hix⟩⟩
          have := card_le_card this
          have := nbr_card hF h1 p j hR3
          omega
        obtain ⟨x, hx, hxp⟩ := this
        obtain ⟨hx1, hxj, R', hR', hjR', hxR'⟩ := mem_filter.1 hx
        obtain ⟨hx1, hxP⟩ := mem_sdiff.1 hx1
        have hxRX := (mem_filter.1 hx1).1
        have hxR := (mem_inter.1 hxRX).1
        obtain ⟨q, q1, q2, q3⟩ := p1.extend (h1.1 _ hR2 _ hxR (Ne.symm hxj))
          fun i hi => ⟨fun e => hR3 i hi (e ▸ hxR), hxp i hi⟩
        refine ⟨q, R', q1, hR', ?_, ?_⟩
        · rw [q3]
          exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_inter.2 ⟨hxR', (mem_inter.1 hxRX).2⟩, R, hR1,
            fun e => hjR' (e ▸ hR2), hxR⟩, hxP⟩
        · intro i hi
          rw [q2 i (by omega)]
          by_cases e : i = j
          · rwa [e]
          · intro hmem
            exact hxp i (by omega) ((h R' hR').1.1 _ hmem _ hxR'
              fun e' => hR3 i (by omega) (e' ▸ hxR))
    obtain ⟨p, -, p1, -⟩ := main (N - 1) (by omega)
    rw [Nat.sub_add_cancel hN] at p1
    exact hP p p1

theorem shared_sum (hF : KF G r) {N : ℕ} (hN : 1 ≤ N) (hP : ∀ p, ¬ IndPath G p N) (X : Finset V) :
    ∀ n (𝓡 : Finset (Finset V)), #𝓡 = n → (∀ R ∈ 𝓡, IsLine G R) →
      ∑ R ∈ 𝓡, #(Shared 𝓡 X R) ≤ 2 * Dl N r r * #𝓡 := by
  intro n
  induction n with
  | zero => intro 𝓡 h _; rw [card_eq_zero] at h; subst h; simp
  | succ n ih =>
    intro 𝓡 hn hl
    have : ∃ R0 ∈ 𝓡, #(Shared 𝓡 X R0) < Dl N r r := by
      by_contra hno
      push Not at hno
      exact lemma1 hF hN hP X r ∅ (by simp) 𝓡 (card_pos.1 (by omega))
        fun R hR => ⟨hl R hR, empty_subset _, by simpa using hno R hR⟩
    obtain ⟨R0, h0, hd⟩ := this
    have h1 := ih (𝓡.erase R0) (by rw [card_erase_of_mem h0]; omega)
      fun R hR => hl R (mem_of_mem_erase hR)
    rw [← add_sum_erase _ _ h0]
    let E : Finset V → Finset V := fun R =>
      (R ∩ X).filter fun a => a ∈ R0 ∧ ¬ ∃ R' ∈ 𝓡.erase R0, R' ≠ R ∧ a ∈ R'
    have h2 : ∀ R ∈ 𝓡.erase R0, #(Shared 𝓡 X R) ≤ #(Shared (𝓡.erase R0) X R) + #(E R) := by
      intro R _
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      obtain ⟨hx1, R', hR', hne, hxR'⟩ := mem_filter.1 hx
      by_cases h : ∃ R' ∈ 𝓡.erase R0, R' ≠ R ∧ x ∈ R'
      · exact mem_union_left _ (mem_filter.2 ⟨hx1, h⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨hx1, ?_, h⟩)
        by_contra h'
        exact h ⟨R', mem_erase.2 ⟨fun e => h' (e ▸ hxR'), hR'⟩, hne, hxR'⟩
    have h3 : ∑ R ∈ 𝓡.erase R0, #(E R) ≤ #(Shared 𝓡 X R0) := by
      rw [← card_biUnion]
      · refine card_le_card fun x hx => ?_
        obtain ⟨R, hR, hx⟩ := mem_biUnion.1 hx
        obtain ⟨hx1, hx2, -⟩ := mem_filter.1 hx
        obtain ⟨hx3, hx4⟩ := mem_inter.1 hx1
        exact mem_filter.2 ⟨mem_inter.2 ⟨hx2, hx4⟩, R, mem_of_mem_erase hR, ne_of_mem_erase hR, hx3⟩
      · intro R hR R' hR' hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        refine (mem_filter.1 hx).2.2 ⟨R', hR', hne.symm, ?_⟩
        exact (mem_inter.1 (mem_filter.1 hx').1).1
    have h4 := sum_le_sum h2
    rw [sum_add_distrib] at h4
    have h5 : #𝓡 = #(𝓡.erase R0) + 1 := by rw [card_erase_of_mem h0]; omega
    rw [h5, mul_add]
    omega

/-- **Lemma 2.** At most half of the lines have many vertices in common with others. -/
theorem lemma2 (hF : KF G r) {N : ℕ} (hN : 1 ≤ N) (hP : ∀ p, ¬ IndPath G p N) (X : Finset V)
    (𝓡 : Finset (Finset V)) (hl : ∀ R ∈ 𝓡, IsLine G R) :
    #𝓡 ≤ 2 * #(𝓡.filter fun R => #(Shared 𝓡 X R) < 4 * Dl N r r) := by
  have h1 := shared_sum hF hN hP X _ 𝓡 rfl hl
  have hD : 1 ≤ Dl N r r := by cases r <;> simp [Dl]
  have h2 := card_filter_add_card_filter_not (s := 𝓡) fun R => #(Shared 𝓡 X R) < 4 * Dl N r r
  have h3 : #(𝓡.filter fun R => ¬ #(Shared 𝓡 X R) < 4 * Dl N r r) * (4 * Dl N r r) ≤
      ∑ R ∈ 𝓡, #(Shared 𝓡 X R) := by
    rw [← smul_eq_mul]
    refine (card_nsmul_le_sum _ (fun R => #(Shared 𝓡 X R)) _ fun R hR => ?_).trans
      (sum_le_sum_of_subset (filter_subset _ _))
    exact not_lt.1 (mem_filter.1 hR).2
  have h4 : #(𝓡.filter fun R => ¬ #(Shared 𝓡 X R) < 4 * Dl N r r) * 2 ≤ #𝓡 := by
    refine Nat.le_of_mul_le_mul_left (c := 2 * Dl N r r) ?_ (by omega)
    calc _ = #(𝓡.filter fun R => ¬ #(Shared 𝓡 X R) < 4 * Dl N r r) * (4 * Dl N r r) := by ring
      _ ≤ _ := h3.trans h1
  omega

end PTDMAXP
