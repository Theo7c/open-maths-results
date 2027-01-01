import Sharp.Cross

/-! The part with no short distances. This implements the fork and diameter
arguments of the aspect-ratio-two proof credited in Section 4 of PROOF.md. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

variable {F Y : Finset V}

structure Aspect (X : Finset V) (d r : ℝ) : Prop where
  dia : Dia X d
  lo : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → d ≤ dist u v
  inter : ∀ u ∈ X, sz (mid X d u) ≤ r

lemma Aspect.sub (A : Aspect X d r) (h : Y ⊆ X) : Aspect Y d r where
  dia := A.dia.sub h
  lo := fun _ hu _ hv => A.lo _ (h hu) _ (h hv)
  inter := by
    intro u hu
    refine (sz_mono ?_).trans (A.inter u (h hu))
    intro x hx
    obtain ⟨hx,he⟩ := mem_mid.mp hx
    exact mem_mid.mpr ⟨h hx,he⟩

/-- A leaf u and a second leaf w with centre a. -/
def Fork (d : ℝ) (u a w : V) :=
  dist a u = d ∧ dist a w = d ∧ line a u = line a w ∧ u ≠ w

def Leaf (X : Finset V) (d : ℝ) (u : V) :=
  ∃ a ∈ X, ∃ w ∈ X, Fork d u a w

def Qual (X : Finset V) (d : ℝ) (u v : V) :=
  dist u v = 2*d ∧ ∃ a ∈ X, ∃ w ∈ X, Fork d u a w ∧ w ≠ v

def diamNbr (X : Finset V) (d : ℝ) (u : V) := X.filter fun x => dist u x = 2*d
@[simp] lemma mem_diamNbr {u x : V} :
    x ∈ diamNbr X d u ↔ x ∈ X ∧ dist u x = 2*d := mem_filter

lemma fork_obs (A : Aspect X d r) (hd : 0 < d) {u a w x : V}
    (ha : a ∈ X) (hx : x ∈ X) (f : Fork d u a w)
    (hux : dist u x = d) (hwx : dist w x = 2*d) : x ∈ mid X d a := by
  obtain ⟨hau,haw,hle,_⟩ := f
  have h1 : d ≤ dist a x := by linarith [dist_triangle_left w x a]
  have h2 : dist a x ≠ d := by
    intro e
    have h := unit_col hd haw e hwx
    rw [← hle] at h
    exact unit_off hau e (by linarith) (by linarith) h
  have h3 : dist a x ≠ 2*d := by
    intro e
    have h := unit_col hd ((dist_comm u a).trans hau) hux e
    rw [line_comm u a, hle, mem_line, haw, hwx, e] at h
    rcases h with h|h|h <;> linarith
  exact mem_mid.mpr ⟨hx,lt_of_le_of_ne h1 (Ne.symm h2),lt_of_le_of_ne (A.dia a ha x hx) h3⟩

lemma Aspect.midpoint (A : Aspect X d r) {u x y : V} (hu : u ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) (g : Same (2*d) L x y)
    (hl : u ∈ L) (hux : u ≠ x) (huy : u ≠ y) :
    dist u x = d ∧ dist u y = d := by
  have hc := g.col hl
  rw [dist_comm x u,dist_comm y u] at hc
  have h1 := A.lo u hu x hx hux
  have h2 := A.lo u hu y hy huy
  have h3 := A.dia u hu x hx
  have h4 := A.dia u hu y hy
  rcases hc with h|h|h <;> constructor <;> linarith

lemma Aspect.off (A : Aspect X d r) (hd : 0 < d) {u v w : V}
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (e : Same (2*d) L u v) (huw : dist u w = 2*d) (hne : w ≠ v) :
    w ∉ L := by
  intro h
  have hn : w ≠ u := by rintro rfl; rw [dist_self] at huw; linarith
  have hp := (A.midpoint hw hu hv e h hn hne).1
  rw [dist_comm] at hp
  linarith

lemma Aspect.either_far (A : Aspect X d r) {w x y : V}
    (hw : w ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (g : Same (2*d) L x y) (hoff : w ∉ L) : d < dist w x ∨ d < dist w y := by
  have hn : w ≠ x := by rintro rfl; exact hoff g.left
  have hm : w ≠ y := by rintro rfl; exact hoff g.right
  by_contra! h
  have h1 := le_antisymm h.1 (A.lo w hw x hx hn)
  have h2 := le_antisymm h.2 (A.lo w hw y hy hm)
  apply hoff
  rw [← g.2,mem_line,dist_comm x w,dist_comm y w,h1,h2,g.1]
  exact .inl (by ring)

lemma qual_cover (A : Aspect X d r) (hd : 0 < d) {u v a w : V}
    (hu : u ∈ X) (hv : v ∈ X) (ha : a ∈ X) (hw : w ∈ X)
    (f : Fork d u a w) (ne : w ≠ v) (e : Same (2*d) L u v)
    (huw : dist u w = 2*d) :
    ∀ x ∈ X, ∀ y ∈ X, Same (2*d) L x y →
      x ∈ insert u (mid X d a ∪ mid X d w) ∨ y ∈ insert u (mid X d a ∪ mid X d w) := by
  intro x hx y hy g
  by_cases hux : u = x
  · exact .inl (mem_insert.mpr (.inl hux.symm))
  by_cases huy : u = y
  · exact .inr (mem_insert.mpr (.inl huy.symm))
  obtain ⟨h1,h2⟩ := A.midpoint hu hx hy g e.left hux huy
  have aux : ∀ z ∈ X, dist u z = d → d < dist w z →
      z ∈ insert u (mid X d a ∪ mid X d w) := by
    intro z hz huz hwz
    apply mem_insert.mpr
    right
    rcases (A.dia w hw z hz).eq_or_lt with h | h
    · exact mem_union_left _ (fork_obs A hd ha hz f huz h)
    · exact mem_union_right _ (mem_mid.mpr ⟨hz,hwz,h⟩)
  exact (A.either_far hw hx hy g (A.off hd hu hv hw e huw ne)).imp
    (aux x hx h1) (aux y hy h2)

variable [Fintype V]

def allPass (_ _ : V) : Prop := True

lemma no_leaf_count {H : Finset V} (hs : H ⊆ X) (no : ∀ a ∈ H, ¬Leaf X d a) (A : Aspect X d r) (B : Budget V D r) (hd : 0 < d)
    (hm : ∀ u ∈ X, sz (miss X d u) ≤ 3*r^3) :
    sz H ≤ 7*r^3 := by
  have hh : ∀ u ∈ H, sz (miss H d u) ≤ 3*r^3 :=
    fun _ hu => (sz_mono (miss_sub hs)).trans (hm _ (hs hu))
  have ht : ∀ u ∈ H, sz (H.filter fun a => ¬allPass u a) ≤ 0 := by
    intro u _
    have he : (H.filter fun a => ¬allPass u a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact (mem_filter.mp hx).2 trivial
    rw [he]; simp [sz]
  have hl := keep_lower (test := allPass) hh ht
  have hf : ∀ L : Set V, sz (arcs H H fun u a => keep d allPass u a ∧ line u a = L)
      ≤ 24*r^2 := by
    intro L
    have hg : ∀ u ∈ H, sz (row H (Same d L) u) ≤ 1 := by
      intro u hu
      apply sz_le_one
      intro a ha b hb
      obtain ⟨ha,ea⟩ := mem_row.mp ha
      obtain ⟨hb,eb⟩ := mem_row.mp hb
      by_contra hn
      exact no a ha ⟨u,hs hu,b,hs hb,ea.1,eb.1,ea.2.trans eb.2.symm,hn⟩
    have h := same_cover (P := Same d L) (L := L) B hd (A.dia.sub hs) zero_le_one (fun _ _ e => e.rev)
      (fun _ _ e => e) hg
    rw [mul_one] at h
    refine (sz_mono ?_).trans h
    intro e he
    obtain ⟨hu,ha,hk,hl⟩ := mem_arcs.mp he
    exact mem_arcs.mpr ⟨hu,ha,hk.1,hl⟩
  have hu := B.line_bound (by norm_num : (0:ℝ) ≤ 24)
    (fun _ _ _ _ h => dist_pos.mp (hd.trans_eq h.1.symm)) hf
  have hpos := B.pos
  change sz H ≤ _
  exact quadratic (b := 3) (c := 24) (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [hl.trans hu])

lemma diameter_covered (A : Aspect X d r) (hd : 0 < d) (hF : F ⊆ X)
    {K : Finset V} (hc : ∀ x ∈ F, ∀ y ∈ F, Same (2*d) L x y → x ∈ K ∨ y ∈ K) :
    sz (arcs F F (Same (2*d) L)) ≤ 2 * sz K := by
  have hno : ∀ x ∈ F, ∀ y ∈ F, dist x y ≠ 2*(2*d) := by
    intro x hx y hy
    linarith [A.dia x (hF hx) y (hF hy)]
  have h := by_cover (fun _ _ e => Same.rev e) zero_le_one hc
    (fun u _ => same_degree_one (by positivity) hno u)
  rwa [mul_one] at h

lemma qual_count (A : Aspect X d r) (B : Budget V D r) (hd : 0 < d) (hF : F ⊆ X) :
    sz (arcs F F (Qual X d)) ≤ 6*r^5 := by
  have hr := B.one
  have hf : ∀ L : Set V, sz (arcs F F fun u v => Qual X d u v ∧ line u v = L)
      ≤ 6*r := by
    intro L
    let E := arcs F F fun u v => Qual X d u v ∧ line u v = L
    rcases E.eq_empty_or_nonempty with h0|h0
    · change sz E ≤ _
      rw [h0]
      simp only [sz,card_empty,Nat.cast_zero]
      linarith
    obtain ⟨⟨u,v⟩,he⟩ := h0
    obtain ⟨hu,hv,⟨huv,a,ha,w,hw,f,ne⟩,hl⟩ := mem_arcs.mp he
    have huw := two_gen hd f.1 f.2.1 f.2.2.1 f.2.2.2
    have hcov := qual_cover A hd (hF hu) (hF hv) ha hw f ne (L := L) ⟨huv,hl⟩ huw
    have hbound := diameter_covered A hd hF (L := L)
      (fun x hx y hy => hcov x (hF hx) y (hF hy))
    have hsub : E ⊆ arcs F F (Same (2*d) L) := by
      intro e h
      obtain ⟨h1,h2,h3,h4⟩ := mem_arcs.mp h
      exact mem_arcs.mpr ⟨h1,h2,h3.1,h4⟩
    have hk : sz (insert u (mid X d a ∪ mid X d w)) ≤ sz (mid X d a ∪ mid X d w) + 1 := by
      unfold sz
      exact_mod_cast card_insert_le u (mid X d a ∪ mid X d w)
    have hk' := hk.trans (add_le_add ((sz_union _ _).trans
      (add_le_add (A.inter _ ha) (A.inter _ hw))) le_rfl)
    refine ((sz_mono hsub).trans hbound).trans ?_
    linarith only [hk',hr]
  have h1 := by_line (fun _ _ _ _ h => dist_pos.mp
    ((show 0 < 2*d by positivity).trans_eq h.1.symm)) hf
  exact h1.trans ((mul_le_mul_of_nonneg_right B.lines (by linarith : (0:ℝ) ≤ 6*r)).trans
    (by apply le_of_eq; ring))


/-- Remove high diameter degrees after choosing fork leaves. A nonqualifying
diameter neighbour has to be the other leaf of any fork chosen at u. -/
lemma sparse_diameter (A : Aspect X d r) (B : Budget V D r) (hd : 0 < d)
    (hm : ∀ u ∈ X, sz (miss X d u) ≤ 3*r^3) :
    ∃ Y ⊆ X, sz X ≤ sz Y + 13*r^3 ∧
      ∀ u ∈ Y, sz (miss Y d u) ≤ 4*r^2 := by
  let F := X.filter (Leaf X d)
  let H := X.filter fun u => ¬ Leaf X d u
  have hF : F ⊆ X := filter_subset _ _
  have hH : H ⊆ X := filter_subset _ _
  have hHc := no_leaf_count hH (fun _ hu => (mem_filter.mp hu).2) A B hd hm
  have hsub : X ⊆ F ∪ H := by
    intro u hu
    by_cases hl : Leaf X d u
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hl⟩)
  have hX := (sz_mono hsub).trans (sz_union _ _)
  let R := row F (Qual X d)
  let Y := F.filter fun u => sz (R u) ≤ r^2
  have hY : Y ⊆ F := filter_subset _ _
  have hsum : ∑ u ∈ F, sz (R u) ≤ 6*r^3 * r^2 := by
    have h := qual_count A B hd hF
    rw [rows] at h
    exact h.trans (by apply le_of_eq; ring)
  have hr := B.one
  have hpos := B.pos
  have hc : sz F ≤ sz Y + 6*r^3 :=
    discard (fun _ _ => sz0 _) (by positivity) hsum
      (P := fun u => sz (R u) ≤ r^2) (fun _ _ h => le_of_not_ge h)
  refine ⟨Y,hY.trans hF,by linarith only [hHc,hX,hc],?_⟩
  intro u hu
  obtain ⟨huF,huR⟩ := mem_filter.mp hu
  obtain ⟨a,ha,w,hw,hf⟩ := (mem_filter.mp huF).2
  have hs : miss Y d u ⊆ ({u,w} : Finset V) ∪ (mid X d u ∪ R u) := by
    intro v hv
    obtain ⟨hv,hne⟩ := mem_miss.mp hv
    by_cases huv : u = v
    · exact mem_union_left _ (mem_insert.mpr (.inl huv.symm))
    by_cases hwv : w = v
    · exact mem_union_left _ (mem_insert.mpr (.inr (mem_singleton.mpr hwv.symm)))
    have huX := hF huF
    have hvX := hF (hY hv)
    rcases (A.dia u huX v hvX).eq_or_lt with heq|hlt
    · exact mem_union_right _ (mem_union_right _
        (mem_row.mpr ⟨hY hv,heq,a,ha,w,hw,hf,hwv⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_mid.mpr ⟨hvX,lt_of_le_of_ne (A.lo u huX v hvX huv) (Ne.symm hne),hlt⟩))
  have h1 := ((sz_mono hs).trans (sz_union _ _)).trans
    (add_le_add (sz_two _ _) ((sz_union _ _).trans (add_le_add (A.inter _ (hF huF)) huR)))
  exact h1.trans (by nlinarith)

def Repeats (Y : Finset V) (d : ℝ) (u : V) :=
  ∃ v ∈ Y, ∃ x ∈ Y, ∃ y ∈ Y, dist u v = 2*d ∧
    Same (2*d) (line u v) x y ∧ u ≠ x ∧ u ≠ y

lemma rare_count (A : Aspect Y d r) (B : Budget V D r) (hd : 0 < d) :
    ∑ u ∈ Y, (if Repeats Y d u then 0 else sz (diamNbr Y d u)) ≤ 2*r^4 := by
  let P : V → V → Prop := fun u v => dist u v = 2*d ∧ ¬Repeats Y d u
  have hf : ∀ L : Set V, sz (arcs Y Y fun u v => P u v ∧ line u v = L) ≤ 2 := by
    intro L
    let E := arcs Y Y fun u v => P u v ∧ line u v = L
    rcases E.eq_empty_or_nonempty with h0|h0
    · change sz E ≤ _
      rw [h0]; simp [sz]
    obtain ⟨⟨u,v⟩,he⟩ := h0
    obtain ⟨hu,hv,⟨huv,hn⟩,hl⟩ := mem_arcs.mp he
    have hcov : ∀ x ∈ Y, ∀ y ∈ Y, Same (2*d) L x y →
        x ∈ ({u} : Finset V) ∨ y ∈ ({u} : Finset V) := by
      intro x hx y hy g
      by_contra! h
      exact hn ⟨v,hv,x,hx,y,hy,huv,⟨g.1,g.2.trans hl.symm⟩,
        fun e => h.1 (mem_singleton.mpr e.symm),fun e => h.2 (mem_singleton.mpr e.symm)⟩
    have hsub : E ⊆ arcs Y Y (Same (2*d) L) := by
      intro e h
      obtain ⟨h1,h2,h3,h4⟩ := mem_arcs.mp h
      exact mem_arcs.mpr ⟨h1,h2,h3.1,h4⟩
    exact ((sz_mono hsub).trans (diameter_covered A hd (Subset.refl Y) hcov)).trans (by simp [sz])
  have h := by_line (fun _ _ _ _ h =>
    dist_pos.mp ((show 0 < 2*d by positivity).trans_eq h.1.symm)) hf
  rw [rows] at h
  have hs : (∑ u ∈ Y, if Repeats Y d u then 0 else sz (diamNbr Y d u)) =
      ∑ u ∈ Y, sz (row Y P u) := by
    apply sum_congr rfl
    intro u _
    by_cases hr : Repeats Y d u
    · have hem : row Y P u = ∅ := by ext v; simp [P,hr]
      simp [hr,hem,sz]
    · have heq : row Y P u = diamNbr Y d u := by ext v; simp [P,hr]
      simp [hr,heq]
  rw [hs]
  linarith only [h,B.lines]

lemma sparse_rare (A : Aspect Y d r) (B : Budget V D r) (hd : 0 < d) :
    ∃ Z ⊆ Y, sz Y ≤ sz Z + 2*r^3 ∧
      ∀ u ∈ Z, Repeats Y d u ∨ sz (diamNbr Y d u) ≤ r := by
  let f : V → ℝ := fun u => if Repeats Y d u then 0 else sz (diamNbr Y d u)
  let P : V → Prop := fun u => Repeats Y d u ∨ sz (diamNbr Y d u) ≤ r
  have hn : ∀ u ∈ Y, 0 ≤ f u := by
    intro u _
    dsimp only [f]
    split
    · exact le_rfl
    · exact sz0 _
  have hs : ∑ u ∈ Y, f u ≤ 2*r^3 * r :=
    (rare_count A B hd).trans (by apply le_of_eq; ring)
  refine ⟨Y.filter P,filter_subset _ _,discard hn B.pos hs ?_,fun _ hu => (mem_filter.mp hu).2⟩
  intro u _ hu
  have h := not_or.mp hu
  simp only [f,h.1,↓reduceIte]
  exact le_of_not_ge h.2

end Sharp
