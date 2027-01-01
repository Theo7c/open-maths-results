import Sharp.Short
import Sharp.Aspect

/-! The two local cases and the counting step for lengths with no double. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V] [Fintype V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

lemma local_bound (B : Budget V D r) (hd : 0 < d) (hT : Dia T d)
    (hm : ∀ u ∈ T, sz (miss T d u) ≤ 3*r^3) :
    sz T ≤ 128*r^3 := by
  let G := T.filter (Good T d r)
  let U := G.filter fun u => 0 < sz (short T d u)
  let W := G.filter fun u => sz (short T d u) = 0
  have hG : G ⊆ T := filter_subset _ _
  have hU : U ⊆ G := filter_subset _ _
  have hW : W ⊆ G := filter_subset _ _
  have hs : G ⊆ U ∪ W := by
    intro u hu
    rcases (sz0 (short T d u)).eq_or_lt with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,h.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
  have hpos : Positive T U d r :=
    ⟨hU.trans hG, fun _ hu => (mem_filter.mp hu).2,
      fun _ hu => (mem_filter.mp (hU hu)).2⟩
  have hW' := hW.trans hG
  have ha : Aspect W d r := by
    refine ⟨hT.sub hW',?_,?_⟩
    · intro u hu x hx hn
      by_contra! h
      have hx' : x ∈ short T d u := mem_short.mpr ⟨hW' hx,dist_pos.mpr hn,h⟩
      have hp : 0 < sz (short T d u) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx'⟩)
      exact hp.ne' (mem_filter.mp hu).2
    · intro u hu
      have hgood : Good T d r u := (mem_filter.mp (hW hu)).2
      unfold Good at hgood
      rw [(mem_filter.mp hu).2,add_zero,mul_one] at hgood
      refine (sz_mono ?_).trans hgood
      intro x hx
      exact mem_mid.mpr ⟨hW' (mem_mid.mp hx).1,(mem_mid.mp hx).2⟩
  have hw := aspect_count ha B hd (fun _ hu =>
    (sz_mono (miss_sub hW')).trans (hm _ (hW' hu)))
  have hu := positive_count B hpos hd hT hm
  have hg : sz T ≤ sz G + 2*r^3 := good_count B hd hT
  have hr := B.pos
  linarith only [hg,(sz_mono hs).trans (sz_union _ _),hw,hu,show 0 ≤ r^3 by positivity]

/-- Group ordered pairs by (length, ambient line). At any allowed length the
absence of its double makes the generator graph on each line a matching. -/
lemma sparse_lengths (B : Budget V D r) (hd : 0 < d) (hX : Dia X d)
    (P : ℝ → Prop) (hP : ∀ b, P b → d ≤ b)
    (hno : ∀ b, P b → ∀ x ∈ X, ∀ y ∈ X, dist x y ≠ 2*b) :
    ∑ u ∈ X, sz (row X (fun u v => P (dist u v)) u) ≤ 24*r^6 := by
  let E := arcs X X fun u v => P (dist u v)
  let g : V × V → ℝ × Set V := fun e => (dist e.1 e.2,line e.1 e.2)
  have hmap : ∀ e ∈ E, g e ∈ D ×ˢ linesF V := by
    intro e he
    have hn := dist_pos.mp (hd.trans_le (hP _ (mem_arcs.mp he).2.2))
    exact mem_product.mpr ⟨B.values _ _ hn,mem_linesF hn⟩
  have hf : ∀ t ∈ D ×ˢ linesF V, sz (E.filter fun e => g e = t) ≤ 24*r^2 := by
    rintro ⟨b,L⟩ _
    by_cases hb : P b
    · have hsub : (E.filter fun e => g e = (b,L)) ⊆ arcs X X (Same b L) := by
        intro e he
        obtain ⟨he,ht⟩ := mem_filter.mp he
        obtain ⟨hu,hv,_⟩ := mem_arcs.mp he
        exact mem_arcs.mpr ⟨hu,hv,Prod.mk.inj ht⟩
      have hdb := hP _ hb
      have hdiam : Dia X b := by
        intro x hx y hy
        linarith [hX x hx y hy]
      have hcount := same_cover (L := L) (P := Same b L) B (hd.trans_le hdb) hdiam
        zero_le_one (fun _ _ e => e.rev) (fun _ _ e => e)
        (fun u _ => same_degree_one (hd.trans_le hdb) (hno b hb) u)
      rw [mul_one] at hcount
      exact (sz_mono hsub).trans hcount
    · have h0 : (E.filter fun e => g e = (b,L)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨he,ht⟩ := mem_filter.mp he
        have hp : P (dist e.1 e.2) := (mem_arcs.mp he).2.2
        exact hb ((Prod.mk.inj ht).1 ▸ hp)
      rw [h0]
      simp only [sz,card_empty,Nat.cast_zero]
      positivity
  have h : sz E ≤ sz (D ×ˢ linesF V) * (24*r^2) := card_le_real hmap hf
  have hsz : sz (D ×ˢ linesF V) = sz D * sz (linesF V) := by
    simp only [sz,card_product,Nat.cast_mul]
  rw [hsz] at h
  rw [← rows]
  exact h.trans ((mul_le_mul_of_nonneg_right B.both (by positivity)).trans
    (by apply le_of_eq; ring))

/-- The vertices incident with pairs at twice the current scale. -/
def ends (X : Finset V) (d : ℝ) := X.filter fun u => ∃ z ∈ X, dist u z = 2*d
omit [Fintype V] in
lemma mem_ends {u : V} : u ∈ ends X d ↔ u ∈ X ∧ ∃ z ∈ X, dist u z = 2*d := mem_filter

def above (X : Finset V) (d : ℝ) (u : V) := row X (fun u v => d < dist u v) u
def atLeast (X : Finset V) (d : ℝ) (u : V) := row X (fun u v => d ≤ dist u v) u

lemma ends_bound (B : Budget V D r) (hd : 0 < d) (hX : Dia X d)
    (hh : ∀ u ∈ X, sz (above X d u) ≤ r^3) :
    sz (ends X d) ≤ 128*r^3 := by
  have hs : ends X d ⊆ X := filter_subset _ _
  apply local_bound B hd (hX.sub hs)
  intro u hu
  obtain ⟨hu,z,hz,huz⟩ := mem_ends.mp hu
  have hsub : miss (ends X d) d u ⊆ above X d u ∪ above X d z := by
    intro x hx
    obtain ⟨hx,hne⟩ := mem_miss.mp hx
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_union_right _ (mem_row.mpr ⟨hs hx,by linarith [dist_triangle_right u z x]⟩)
    · exact mem_union_left _ (mem_row.mpr ⟨hs hx,h⟩)
  have hpos := B.pos
  exact ((sz_mono hsub).trans (sz_union _ _)).trans
    ((add_le_add (hh u hu) (hh z hz)).trans (by linarith [show 0 ≤ r^3 by positivity]))

end Sharp
