import Sharp.Weight

/-! A line with three unit generators at one centre has rigid cross distances.
The witnesses from its active endpoints are disjoint. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

def Crossed (d : ℝ) (u p q : V) : Prop :=
  (dist u p = 2*d ∧ dist u q = d) ∨ (dist u p = d ∧ dist u q = 2*d)

lemma Crossed.rev {u p q : V} (h : Crossed d u p q) : Crossed d u q p :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

lemma cross_of_ge {u p q : V} (hd : 0 < d) (e : Same d L p q)
    (hu : u ∈ L) (ha : d ≤ dist u p) (hb : d ≤ dist u q)
    (ha' : dist u p ≤ 2*d) (hb' : dist u q ≤ 2*d) :
    Crossed d u p q := by
  have h := e.col hu
  rw [dist_comm p u, dist_comm q u] at h
  rcases h with h|h|h
  · exfalso; linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma same_far {b v z : V} (_hd : 0 < d) (hT : Dia T d) (e : Same d L b v)
    (hv : v ∈ T) (hz : z ∈ T) (hl : z ∈ L) (h : d < dist b z) :
    dist v z + d = dist b z := by
  have hc := e.col hl
  have := hT v hv z hz
  rcases hc with h'|h'|h' <;> linarith [dist_nonneg (x := v) (y := z)]

variable [Fintype V]

lemma equi_near {b : V} (hd : 0 < d) (z : V) :
    sz ((row X (Same d L) b).filter fun v => dist v z < d) ≤ 1 := by
  apply sz_le_one
  intro x hx y hy
  obtain ⟨hx,hxz⟩ := mem_filter.mp hx
  obtain ⟨hy,hyz⟩ := mem_filter.mp hy
  by_contra hne
  have h := (mem_row.mp hx).2.fork (mem_row.mp hy).2 hd hne
  linarith [dist_triangle_right x y z]

def Star (T : Finset V) (d : ℝ) (L : Set V) (b : V) : Prop :=
  2 < sz (row T (Same d L) b)

def Active (T : Finset V) (d : ℝ) (L : Set V) (u a : V) : Prop :=
  Same d L u a ∧ (Star T d L u ∨ Star T d L a)

omit [Fintype V] in
lemma Active.rev {u a : V} (h : Active T d L u a) : Active T d L a u :=
  ⟨h.1.rev,h.2.symm⟩

lemma Star.extreme {b z : V} (h : Star T d L b) (hd : 0 < d) (hT : Dia T d)
    (hb : b ∈ T) (hz : z ∈ T) (hl : z ∈ L) (hfar : d < dist b z) :
    dist b z = 2*d := by
  by_contra hne
  have hlt := lt_of_le_of_ne (hT b hb z hz) hne
  have hsub : row T (Same d L) b ⊆
      (row T (Same d L) b).filter fun v => dist v z < d := by
    intro v hv
    obtain ⟨ht,e⟩ := mem_row.mp hv
    exact mem_filter.mpr ⟨hv, by linarith [same_far hd hT e ht hz hl hfar]⟩
  have hle := (sz_mono hsub).trans (equi_near hd z)
  unfold Star at h
  linarith

lemma Star.outside {b p q : V} (h : Star T d L b) (hd : 0 < d) (hT : Dia T d)
    (hb : b ∈ L) (hp : p ∈ T) (hq : q ∈ T) (e : Same d L p q)
    (np : b ≠ p) (nq : b ≠ q) : d < dist b p ∨ d < dist b q := by
  by_contra! he
  have hc := e.col hb
  rw [dist_comm p b,dist_comm q b] at hc
  have hp0 := dist_pos.mpr np
  have hq0 := dist_pos.mpr nq
  have hpp : dist b p < d := by rcases hc with a|a|a <;> linarith
  have hqq : dist b q < d := by rcases hc with a|a|a <;> linarith
  let R := row T (Same d L) b
  have hsub : R ⊆ (R.filter fun v => dist v p < d) ∪ (R.filter fun v => dist v q < d) := by
    intro v hv
    obtain ⟨ht,g⟩ := mem_row.mp hv
    by_cases h1 : dist v p < d
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h1⟩)
    by_cases h2 : dist v q < d
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h2⟩)
    have hg := cross_of_ge hd e g.right (le_of_not_gt h1) (le_of_not_gt h2)
      (hT v ht p hp) (hT v ht q hq)
    have hvb := g.rev.1
    rcases hg with h'|h'
    · linarith [dist_triangle v b p]
    · linarith [dist_triangle v b q]
  have hl := ((sz_mono hsub).trans (sz_union _ _)).trans
    (add_le_add (equi_near hd p) (equi_near hd q))
  have : 2 < sz R := h
  linarith

lemma Star.cross_aux {b u p q : V} (h : Star T d L b) (hd : 0 < d) (hT : Dia T d)
    (hb : b ∈ T) (hu : u ∈ T) (hp : p ∈ T) (hq : q ∈ T)
    (g : Same d L b u) (e : Same d L p q) (nq : u ≠ q) (hf : d < dist b p) :
    Crossed d b p q ∧ Crossed d u p q := by
  have hbp := h.extreme hd hT hb hp e.left hf
  have hup : dist u p = d := by linarith [same_far hd hT g hu hp e.left hf]
  have hbq : dist b q = d := by
    have c := e.col g.left
    rw [dist_comm p b, dist_comm q b] at c
    rcases c with hc|hc|hc <;> linarith [hT b hb q hq,dist_nonneg (x := b) (y := q)]
  have huq : dist u q = 2*d := by
    have c := e.col g.right
    rw [dist_comm p u,dist_comm q u] at c
    rcases c with hc|hc|hc <;> linarith [dist_pos.mpr nq]
  exact ⟨.inl ⟨hbp,hbq⟩,.inr ⟨hup,huq⟩⟩

lemma Star.cross {b u p q : V} (h : Star T d L b) (hd : 0 < d) (hT : Dia T d)
    (hb : b ∈ T) (hu : u ∈ T) (hp : p ∈ T) (hq : q ∈ T)
    (g : Same d L b u) (e : Same d L p q)
    (bp : b ≠ p) (bq : b ≠ q) (up : u ≠ p) (uq : u ≠ q) :
    Crossed d b p q ∧ Crossed d u p q := by
  rcases h.outside hd hT g.left hp hq e bp bq with hf | hf
  · exact h.cross_aux hd hT hb hu hp hq g e uq hf
  · obtain ⟨h1,h2⟩ := h.cross_aux hd hT hb hu hq hp g e.rev up hf
    exact ⟨h1.rev,h2.rev⟩

lemma Active.cross {u a p q : V} (e : Active T d L u a)
    (hd : 0 < d) (hT : Dia T d) (hu : u ∈ T) (ha : a ∈ T) (hp : p ∈ T) (hq : q ∈ T)
    (g : Same d L p q) (up : u ≠ p) (uq : u ≠ q) : Crossed d u p q := by
  by_cases ap : a = p
  · subst p
    exact .inr ⟨e.1.1, e.1.rev.fork g hd uq⟩
  by_cases aq : a = q
  · subst q
    exact .inl ⟨e.1.rev.fork g.rev hd up, e.1.1⟩
  rcases e.2 with h | h
  · exact (h.cross hd hT hu ha hp hq e.1 g up uq ap aq).1
  · exact (h.cross hd hT ha hu hp hq e.1.rev g ap aq up uq).2

def wit (T : Finset V) (d : ℝ) (u a : V) :=
  (short T d u).filter fun x => dist a x = d

omit [Fintype V] in
@[simp] lemma mem_wit {u a x : V} :
    x ∈ wit T d u a ↔ x ∈ short T d u ∧ dist a x = d := mem_filter

omit [Fintype V] in
lemma wit_off {u a x : V} (e : Same d L u a) (h : x ∈ wit T d u a) : x ∉ L := by
  obtain ⟨hx,ha⟩ := mem_wit.mp h
  obtain ⟨_,h0,h1⟩ := mem_short.mp hx
  rw [← e.rev.2]
  exact unit_off e.rev.1 ha h0 (by linarith)

lemma wit_disjoint {u a v b x : V} (hd : 0 < d) (hT : Dia T d)
    (hu : u ∈ T) (ha : a ∈ T) (hv : v ∈ T) (hb : b ∈ T)
    (e : Active T d L u a) (f : Active T d L v b)
    (hx : x ∈ wit T d u a) (hy : x ∈ wit T d v b) : u = v := by
  obtain ⟨hx,hax⟩ := mem_wit.mp hx
  have hux := (mem_short.mp hx).2.2
  have hvx := (mem_short.mp (mem_wit.mp hy).1).2.2
  by_contra hn
  have hn' : v ≠ a := by rintro rfl; linarith
  rcases f.cross hd hT hv hb hu ha e.1 (Ne.symm hn) hn' with c|c
  · linarith [dist_triangle_right v u x]
  · linarith [dist_triangle_right v a x]

omit [Fintype V] in
lemma wit_cover_aux {u a p q x : V} (hT : Dia T d)
    (hp : p ∈ T) (e : Same d L u a) (g : Same d L p q)
    (h1 : dist u p = 2*d) (h2 : dist u q = d) (hx : x ∈ wit T d u a) :
    x ∈ mid T d p ∪ mid T d q := by
  obtain ⟨ht,_,hu⟩ := mem_short.mp (mem_wit.mp hx).1
  have hp1 : d < dist p x := by linarith [dist_triangle_right u p x]
  by_cases hp2 : dist p x < 2*d
  · exact mem_union_left _ (mem_mid.mpr ⟨ht,hp1,hp2⟩)
  have hp3 : dist p x = 2*d := le_antisymm (hT p hp x ht) (le_of_not_gt hp2)
  have hq1 : d ≤ dist q x := by linarith [dist_triangle p q x,g.1]
  have hq2 : dist q x ≠ d := by
    intro h
    apply wit_off e hx
    rw [← g.rev.2]
    exact unit_col (by linarith [dist_nonneg (x := u) (y := x)]) g.rev.1 h hp3
  have hq3 : dist q x < 2*d := by linarith [dist_triangle_left q x u]
  exact mem_union_right _ (mem_mid.mpr ⟨ht,lt_of_le_of_ne hq1 (Ne.symm hq2),hq3⟩)

lemma wit_cover {u a p q : V} (hd : 0 < d) (hT : Dia T d) (e : Active T d L u a)
    (hu : u ∈ T) (ha : a ∈ T) (hp : p ∈ T) (hq : q ∈ T) (g : Same d L p q)
    (up : u ≠ p) (uq : u ≠ q) : wit T d u a ⊆ mid T d p ∪ mid T d q := by
  intro x hx
  rcases e.cross hd hT hu ha hp hq g up uq with h|h
  · exact wit_cover_aux hT hp e.1 g h.1 h.2 hx
  · rw [union_comm]
    exact wit_cover_aux hT hq e.1 g.rev h.2 h.1 hx

lemma wit_leaf {u v a : V} (hd : 0 < d) (hT : Dia T d) (hv : v ∈ T)
    (e : Same d L u a) (g : Same d L v a) (hn : u ≠ v) :
    wit T d u a ⊆ mid T d v := by
  intro x hx
  obtain ⟨hs,ha⟩ := mem_wit.mp hx
  obtain ⟨ht,_,hu⟩ := mem_short.mp hs
  have h1 : d < dist v x := by
    linarith [e.rev.fork g.rev hd hn,dist_triangle_right u v x]
  have h2 : dist v x ≠ 2*d := by
    intro h
    apply wit_off e hx
    rw [← g.rev.2]
    exact unit_col hd g.rev.1 ha h
  exact mem_mid.mpr ⟨ht,h1,lt_of_le_of_ne (hT v hv x ht) h2⟩

end Sharp
