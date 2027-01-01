import Sharp.Basic

/-! The normalized intermediate degrees sum to at most twice the number of
(line, length) choices. Lengths strictly above d give matchings. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V] [Fintype V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

lemma same_degree_one {b : ℝ} (hb : 0 < b)
    (hno : ∀ x ∈ X, ∀ y ∈ X, dist x y ≠ 2 * b) (u : V) :
    sz (row X (Same b L) u) ≤ 1 := by
  apply sz_le_one
  intro x hx y hy
  obtain ⟨hx,hux⟩ := mem_row.mp hx
  obtain ⟨hy,huy⟩ := mem_row.mp hy
  by_contra hne
  exact hno x hx y hy (hux.fork huy hb hne)

lemma intermediate_card {b : ℝ} {u : V} (hd : 0 < d) (hT : Dia T d)
    (hb : d < b) (hb' : b < 2*d) (hu : u ∈ T) (hl : u ∈ L) :
    sz (arcs T T (Same b L)) ≤ 2 * (1 + sz (short T d u)) := by
  let K := insert u (short T d u)
  have hcov : ∀ x ∈ T, ∀ y ∈ T, Same b L x y → x ∈ K ∨ y ∈ K := by
    intro x hx y hy he
    by_contra! h
    have hxx : d ≤ dist u x := by
      by_contra! hlt
      apply h.1
      by_cases eq : x = u
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_short.mpr ⟨hx,dist_pos.mpr (Ne.symm eq),hlt⟩))
    have hyy : d ≤ dist u y := by
      by_contra! hlt
      apply h.2
      by_cases eq : y = u
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_short.mpr ⟨hy,dist_pos.mpr (Ne.symm eq),hlt⟩))
    have hc := he.col hl
    rw [dist_comm x u,dist_comm y u] at hc
    have h1 := hT u hu x hx
    have h2 := hT u hu y hy
    rcases hc with h | h | h <;> linarith
  have hno : ∀ x ∈ T, ∀ y ∈ T, dist x y ≠ 2 * b :=
    fun x hx y hy => by linarith [hT x hx y hy]
  have h1 := by_cover (fun _ _ e => Same.rev e) zero_le_one hcov
    (fun a _ => same_degree_one (hd.trans hb) hno a)
  have hk : sz K ≤ sz (short T d u) + 1 := by
    unfold sz K
    exact_mod_cast card_insert_le u (short T d u)
  linarith

/-- Bounding one weighted fibre without dividing by its possibly zero size. -/
lemma mass_le_two {α : Type*} {A : Finset α} {w : α → ℝ}
    (h : ∀ a ∈ A, sz A * w a ≤ 2) : ∑ a ∈ A, w a ≤ 2 := by
  rcases A.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hp : 0 < sz A := Nat.cast_pos.mpr h0.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  exact total h

lemma weighted (B : Budget V D r) (hd : 0 < d) (hT : Dia T d) :
    ∑ u ∈ T, sz (mid T d u) / (1 + sz (short T d u)) ≤ 2 * r^4 := by
  let P : V → V → Prop := fun a b => d < dist a b ∧ dist a b < 2*d
  let E := arcs T T P
  let w : V → ℝ := fun u => 1 / (1 + sz (short T d u))
  let g : V × V → ℝ × Set V := fun e => (dist e.1 e.2, line e.1 e.2)
  have hg : ∀ e ∈ E, g e ∈ D ×ˢ linesF V := by
    intro e he
    obtain ⟨_,_,h,_⟩ := mem_arcs.mp he
    have hn := dist_pos.mp (hd.trans h)
    exact mem_product.mpr ⟨B.values _ _ hn,mem_linesF hn⟩
  have hf : ∀ z ∈ D ×ˢ linesF V,
      ∑ e ∈ E with g e = z, w e.1 ≤ 2 := by
    rintro ⟨b,L⟩ _
    apply mass_le_two
    intro e he
    obtain ⟨he,heq⟩ := mem_filter.mp he
    obtain ⟨hu,_,hb,hb'⟩ := mem_arcs.mp he
    have he' : Same b L e.1 e.2 := Prod.mk.inj heq
    rw [he'.1] at hb hb'
    have hsub : (E.filter fun e => g e = (b,L)) ⊆ arcs T T (Same b L) := by
      intro f hf
      obtain ⟨hf,hg⟩ := mem_filter.mp hf
      obtain ⟨h1,h2,_⟩ := mem_arcs.mp hf
      exact mem_arcs.mpr ⟨h1,h2,Prod.mk.inj hg⟩
    have ht := (sz_mono hsub).trans (intermediate_card hd hT hb hb' hu he'.left)
    dsimp only [w]
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by have := sz0 (short T d e.1); linarith)).mpr ht
  have hw := total hf
  rw [sum_fiberwise_of_maps_to hg (fun e => w e.1)] at hw
  have hsz : sz (D ×ˢ linesF V) = sz D * sz (linesF V) := by
    simp only [sz, card_product, Nat.cast_mul]
  rw [hsz] at hw
  have heq : ∑ u ∈ T, sz (mid T d u) / (1 + sz (short T d u)) =
      ∑ e ∈ E, w e.1 := by
    rw [show E = arcs T T P from rfl, weighted_rows]
    apply sum_congr rfl
    intro u _
    have hrow : row T P u = mid T d u := by ext x; simp [P]
    rw [hrow]
    dsimp only [w]
    ring
  rw [heq]
  linarith only [hw,B.both]

def Good (T : Finset V) (d r : ℝ) (u : V) :=
  sz (mid T d u) ≤ r * (1 + sz (short T d u))

lemma good_count (B : Budget V D r) (hd : 0 < d) (hT : Dia T d) :
    sz T ≤ sz (T.filter (Good T d r)) + 2*r^3 := by
  apply discard (f := fun u => sz (mid T d u) / (1+sz (short T d u))) (t := r)
  · intro u _
    exact div_nonneg (sz0 _) (add_nonneg zero_le_one (sz0 _))
  · exact B.pos
  · linarith only [weighted B hd hT]
  · intro u _ hn
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (sz0 _))]
    exact (not_le.mp hn).le

end Sharp
