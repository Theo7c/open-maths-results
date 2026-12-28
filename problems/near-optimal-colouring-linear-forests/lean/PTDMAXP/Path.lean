import PTDMAXP.PathDefs

/-! # Induced paths, components, and paper Lemma 3 for a general chain of properties -/

namespace PTD
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `p 0, ..., p (n-1)` is an induced path. -/
def IndPath (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → p i ≠ p j ∧ (G.Adj (p i) (p j) ↔ j = i + 1)

theorem IndPath.isIndContained {p : ℕ → V} {n : ℕ} (h : IndPath G p n) :
    (pathGraph n).IsIndContained G := by
  have key : ∀ a b : Fin n, a ≠ b → p a ≠ p b := by
    intro a b hab
    rcases lt_or_gt_of_ne (fun h' => hab (Fin.ext h') : a.val ≠ b.val) with h' | h'
    · exact (h _ _ h' b.2).1
    · exact (h _ _ h' a.2).1.symm
  refine ⟨⟨⟨fun i => p i, fun a b hab => by_contra fun hne => key a b hne hab⟩, ?_⟩⟩
  intro a b
  change G.Adj (p a) (p b) ↔ _
  rw [pathGraph_adj]
  rcases lt_trichotomy a.val b.val with h' | h' | h'
  · rw [(h _ _ h' b.2).2]; omega
  · rw [h']; simp
  · rw [G.adj_comm, (h _ _ h' a.2).2]; omega

/-- Extend an induced path by one vertex. -/
theorem IndPath.extend {p : ℕ → V} {n : ℕ} (h : IndPath G p (n + 1)) {x : V}
    (hadj : G.Adj (p n) x) (hx : ∀ i < n, p i ≠ x ∧ ¬ G.Adj (p i) x) :
    ∃ q : ℕ → V, IndPath G q (n + 2) ∧ (∀ i ≤ n, q i = p i) ∧ q (n + 1) = x := by
  refine ⟨fun i => if i ≤ n then p i else x, ?_, fun i hi => by simp [hi], by simp⟩
  intro i j hij hj
  have hi : i ≤ n := by omega
  by_cases hjn : j ≤ n
  · simpa [hi, hjn] using h i j hij (by omega)
  · obtain rfl : j = n + 1 := by omega
    simp only [hi, hjn, ite_true, ite_false]
    rcases Nat.lt_or_ge i n with h1 | h1
    · refine ⟨(hx i h1).1, iff_of_false (hx i h1).2 (by omega)⟩
    · obtain rfl : i = n := by omega
      exact ⟨hadj.ne, iff_of_true hadj rfl⟩

theorem indPath_one (x : V) : IndPath G (fun _ => x) 1 := fun i j _ _ => by omega

/-- `A` and `B` are disjoint with no edges between them. -/
def Anti (G : SimpleGraph V) (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b

/-- No split into two nonempty parts without edges between them. -/
def Conn (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ A ⊆ C, A.Nonempty → A ≠ C → ∃ a ∈ A, ∃ b ∈ C \ A, G.Adj a b

/-- If a property passes to unions of sets with no edges between them and fails for `X`,
it fails for a component of `X`. (Paper (L1).) -/
theorem exists_comp (P : Finset V → Prop) (h0 : P ∅)
    (hU : ∀ A B, Anti G A B → P A → P B → P (A ∪ B)) {X : Finset V} (hX : ¬ P X) :
    ∃ C ⊆ X, ¬ P C ∧ C.Nonempty ∧ Conn G C ∧ ∀ a ∈ C, ∀ b ∈ X \ C, ¬ G.Adj a b := by
  let S := X.powerset.filter fun C => ¬ P C ∧ ∀ a ∈ C, ∀ b ∈ X \ C, ¬ G.Adj a b
  have hS : S.Nonempty := ⟨X, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hX,
    fun a _ b hb => absurd (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2⟩⟩
  obtain ⟨C, hC, hmin⟩ := S.exists_min_image card hS
  simp only [S, mem_filter, mem_powerset] at hC hmin
  obtain ⟨hCX, hPC, hout⟩ := hC
  refine ⟨C, hCX, hPC, ?_, ?_, hout⟩
  · rw [nonempty_iff_ne_empty]; rintro rfl; exact hPC h0
  · intro A hA hAn hAC
    by_contra hno
    push Not at hno
    have hlt : #A < #C := card_lt_card (hA.ssubset_of_ne hAC)
    have hlt2 : #(C \ A) < #C := card_lt_card (sdiff_ssubset hA hAn)
    have h1 : P A := by
      by_contra h
      refine absurd (hmin A ⟨hA.trans hCX, h, fun a ha b hb => ?_⟩) (by omega)
      by_cases hbC : b ∈ C
      · exact hno a ha b (mem_sdiff.2 ⟨hbC, (mem_sdiff.1 hb).2⟩)
      · exact hout a (hA ha) b (mem_sdiff.2 ⟨(mem_sdiff.1 hb).1, hbC⟩)
    have h2 : P (C \ A) := by
      by_contra h
      refine absurd (hmin (C \ A) ⟨sdiff_subset.trans hCX, h, fun a ha b hb => ?_⟩) (by omega)
      by_cases hbC : b ∈ C
      · have : b ∈ A := by
          by_contra hbA
          exact (mem_sdiff.1 hb).2 (mem_sdiff.2 ⟨hbC, hbA⟩)
        exact fun e => hno b this a ha e.symm
      · exact hout a (mem_sdiff.1 ha).1 b (mem_sdiff.2 ⟨(mem_sdiff.1 hb).1, hbC⟩)
    apply hPC
    rw [← union_sdiff_of_subset hA]
    exact hU _ _ (fun a ha b hb => ⟨fun e => (mem_sdiff.1 hb).2 (e ▸ ha), hno a ha b hb⟩) h1 h2

/-- `C \ N(p)`. -/
noncomputable def del (G : SimpleGraph V) (C : Finset V) (p : V) : Finset V :=
  C.filter fun v => ¬ G.Adj p v

/-- **Paper Lemma 3**, for any chain of properties `P 0, P 1, ...`. -/
theorem lemma3 {t : ℕ} (ht : 1 ≤ t) (hpath : ∀ p, ¬ IndPath G p t)
    (P : ℕ → Finset V → Prop) (h0 : ∀ j, P j ∅)
    (hU : ∀ j A B, Anti G A B → P j A → P j B → P j (A ∪ B))
    (hadd : ∀ j X v, P j (X.erase v) → P (j + 1) X)
    {X : Finset V} (hX : ¬ P t X) :
    ∃ j < t, ∃ C ⊆ X, ∃ p ∈ X, p ∉ C ∧ ¬ P (j + 1) C ∧ P j (del G C p) := by
  by_contra hcon
  have star : ∀ j < t, ∀ C ⊆ X, ∀ p ∈ X, p ∉ C → ¬ P (j + 1) C → ¬ P j (del G C p) :=
    fun j hj C hC p hp hpC h1 h2 => hcon ⟨j, hj, C, hC, p, hp, hpC, h1, h2⟩
  have main : ∀ i < t, ∃ (p : ℕ → V) (C : Finset V), IndPath G p (i + 1) ∧ C ⊆ X ∧ Conn G C ∧
      ¬ P (t - 1 - i) C ∧ (∀ k ≤ i, p k ∈ X ∧ p k ∉ C) ∧ (∃ a ∈ C, G.Adj (p i) a) ∧
      ∀ k < i, ∀ a ∈ C, ¬ G.Adj (p k) a := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨C0, hC0, hP0, ⟨x, hx⟩, hconn, -⟩ := exists_comp (G := G) (P t) (h0 t) (hU t) hX
      have h1 : ¬ P (t - 1) (C0.erase x) := fun h => hP0 (by
        have := hadd (t - 1) C0 x h
        rwa [Nat.sub_add_cancel ht] at this)
      obtain ⟨C, hC, hPC, hCn, hCc, hout⟩ := exists_comp (G := G) (P (t - 1)) (h0 _) (hU _) h1
      have hxC : x ∉ C := fun h => (mem_erase.1 (hC h)).1 rfl
      obtain ⟨a, ha, b, hb, hab⟩ := hconn C (hC.trans (erase_subset _ _)) hCn
        (fun h => hxC (h ▸ hx))
      have hbx : b = x := by
        by_contra hne
        exact hout a ha b (mem_sdiff.2 ⟨mem_erase.2 ⟨hne, (mem_sdiff.1 hb).1⟩,
          (mem_sdiff.1 hb).2⟩) hab
      subst hbx
      exact ⟨fun _ => b, C, indPath_one b, (hC.trans (erase_subset _ _)).trans hC0, hCc,
        by simpa using hPC, fun k _ => ⟨hC0 hx, hxC⟩, ⟨a, ha, hab.symm⟩, fun k hk => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨p, C, hp, hCX, hCc, hPC, hpk, ⟨y, hy, hpy⟩, hnone⟩ := ih (by omega)
      have h1 : ¬ P (t - 1 - (i + 1)) (del G C (p i)) :=
        star _ (by omega) C hCX (p i) (hpk i le_rfl).1 (hpk i le_rfl).2
          (by rwa [show t - 1 - (i + 1) + 1 = t - 1 - i by omega])
      obtain ⟨D, hD, hPD, hDn, hDc, hout⟩ := exists_comp (G := G) (P _) (h0 _) (hU _) h1
      have hDC : D ⊆ C := hD.trans (filter_subset _ _)
      have hyD : y ∉ D := fun h => (mem_filter.1 (hD h)).2 hpy
      obtain ⟨a, ha, b, hb, hab⟩ := hCc D hDC hDn (fun h => hyD (h ▸ hy))
      obtain ⟨hbC, hbD⟩ := mem_sdiff.1 hb
      have hpb : G.Adj (p i) b := by
        by_contra hne
        exact hout a ha b (mem_sdiff.2 ⟨mem_filter.2 ⟨hbC, hne⟩, hbD⟩) hab
      obtain ⟨q, hq, hqp, hqb⟩ := hp.extend hpb fun k hk =>
        ⟨fun e => (hpk k hk.le).2 (e ▸ hbC), hnone k hk b hbC⟩
      refine ⟨q, D, hq, hDC.trans hCX, hDc, hPD, ?_, ⟨a, ha, hqb ▸ hab.symm⟩, ?_⟩
      · intro k hk
        rcases Nat.lt_or_ge i k with h | h
        · obtain rfl : k = i + 1 := by omega
          rw [hqb]; exact ⟨hCX hbC, hbD⟩
        · rw [hqp k h]; exact ⟨(hpk k h).1, fun h' => (hpk k h).2 (hDC h')⟩
      · intro k hk a ha
        rw [hqp k (by omega)]
        rcases Nat.lt_or_ge k i with h | h
        · exact hnone k h a (hDC ha)
        · obtain rfl : k = i := by omega
          exact (mem_filter.1 (hD ha)).2
  obtain ⟨p, C, hp, -⟩ := main (t - 1) (by omega)
  rw [Nat.sub_add_cancel ht] at hp
  exact hpath p hp

end PTD
