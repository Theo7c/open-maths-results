import CCExt.Counting

/-! Finite counting tools. All lines in this development are ambient lines. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u v

section Counts
variable {α : Type u} {β : Type v}

abbrev sz (X : Finset α) : ℝ := X.card

lemma sz0 (X : Finset α) : 0 ≤ sz X := Nat.cast_nonneg _
lemma sz_mono {A B : Finset α} (h : A ⊆ B) : sz A ≤ sz B :=
  Nat.cast_le.mpr (card_le_card h)
lemma sz_union [DecidableEq α] (A B : Finset α) : sz (A ∪ B) ≤ sz A + sz B := by
  unfold sz
  exact_mod_cast card_union_le A B
lemma sz_two [DecidableEq α] (a b : α) : sz ({a,b} : Finset α) ≤ 2 := by
  have h : ({a,b} : Finset α).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  unfold sz
  exact_mod_cast h

lemma sz_le_one {A : Finset α} (h : ∀ a ∈ A, ∀ b ∈ A, a = b) : sz A ≤ 1 := by
  have h' : A.card ≤ 1 := card_le_one.mpr h
  unfold sz
  exact_mod_cast h'

lemma mass {A : Finset α} {f : α → ℝ} {a : ℝ} (h : ∀ i ∈ A, a ≤ f i) :
    sz A * a ≤ ∑ i ∈ A, f i := by
  simpa only [sum_const, nsmul_eq_mul, sz] using
    (sum_le_sum h : ∑ _i ∈ A, a ≤ ∑ i ∈ A, f i)

lemma total {A : Finset α} {f : α → ℝ} {a : ℝ} (h : ∀ i ∈ A, f i ≤ a) :
    ∑ i ∈ A, f i ≤ sz A * a := by
  simpa only [sum_const, nsmul_eq_mul, sz] using
    (sum_le_sum h : ∑ i ∈ A, f i ≤ ∑ _i ∈ A, a)

lemma count_high {A : Finset α} {f : α → ℝ} {c t : ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (ht : 0 < t) (hs : ∑ i ∈ A, f i ≤ c * t)
    {P : α → Prop} [DecidablePred P] (hp : ∀ i ∈ A, P i → t ≤ f i) :
    sz (A.filter P) ≤ c := by
  apply le_of_mul_le_mul_right _ ht
  exact (mass (f := f) (fun i hi =>
    hp i (mem_filter.mp hi).1 (mem_filter.mp hi).2)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset P A)
      (fun i hi _ => hf i hi)).trans hs)

lemma discard {A : Finset α} {f : α → ℝ} {c t : ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (ht : 0 < t) (hs : ∑ i ∈ A, f i ≤ c * t)
    {P : α → Prop} [DecidablePred P] (hp : ∀ i ∈ A, ¬P i → t ≤ f i) :
    sz A ≤ sz (A.filter P) + c := by
  have h := count_high hf ht hs (P := fun i => ¬P i) hp
  have e := card_filter_add_card_filter_not (s := A) P
  have e' : sz (A.filter P) + sz (A.filter fun i => ¬P i) = sz A := by
    unfold sz
    exact_mod_cast e
  exact e'.symm.trans_le (add_le_add le_rfl h)

def row (Y : Finset β) (P : α → β → Prop) (x : α) : Finset β := Y.filter (P x)
def arcs (X : Finset α) (Y : Finset β) (P : α → β → Prop) : Finset (α × β) :=
  (X ×ˢ Y).filter fun e => P e.1 e.2

@[simp] lemma mem_row {Y : Finset β} {P : α → β → Prop} {x : α} {y : β} :
    y ∈ row Y P x ↔ y ∈ Y ∧ P x y := mem_filter

@[simp] lemma mem_arcs {X : Finset α} {Y : Finset β} {P : α → β → Prop} {e : α × β} :
    e ∈ arcs X Y P ↔ e.1 ∈ X ∧ e.2 ∈ Y ∧ P e.1 e.2 := by
  simp only [arcs, mem_filter, mem_product, and_assoc]

lemma weighted_rows (X : Finset α) (Y : Finset β) (P : α → β → Prop) (w : α → ℝ) :
    ∑ e ∈ arcs X Y P, w e.1 = ∑ x ∈ X, sz (row Y P x) * w x := by
  rw [arcs, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  change (∑ a ∈ Y, if P x a then w x else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma rows (X : Finset α) (Y : Finset β) (P : α → β → Prop) :
    sz (arcs X Y P) = ∑ x ∈ X, sz (row Y P x) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, sz] using
    weighted_rows X Y P (fun _ => 1)

lemma sz_filter (Z : Finset α) (p : α → Prop) :
    sz (Z.filter p) = ∑ z ∈ Z, if p z then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma row_flip (X : Finset α) (Y : Finset β) (P : α → β → Prop) :
    ∑ x ∈ X, sz (row Y P x) = ∑ y ∈ Y, sz (row X (fun b a => P a b) y) := by
  simp only [row, sz_filter]
  exact sum_comm

lemma row_bound {X : Finset α} {Y : Finset β} {P : α → β → Prop} {b : ℝ}
    (h : ∀ x ∈ X, sz (row Y P x) ≤ b) : sz (arcs X Y P) ≤ sz X * b := by
  rw [rows]
  exact total h

lemma split_pairs [DecidableEq α] {A : Finset α} {P Q : α → α → Prop}
    (h : ∀ u ∈ A, ∀ a ∈ A, P u a → Q u a ∨ Q a u) :
    sz (arcs A A P) ≤ 2 * sz (arcs A A Q) := by
  have hs : arcs A A P ⊆ arcs A A Q ∪ (arcs A A Q).image Prod.swap := by
    rintro ⟨u,a⟩ he
    obtain ⟨hu,ha,hp⟩ := mem_arcs.mp he
    rcases h u hu a ha hp with hq | hq
    · exact mem_union_left _ (mem_arcs.mpr ⟨hu,ha,hq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(a,u),mem_arcs.mpr ⟨ha,hu,hq⟩,rfl⟩)
  have hi : sz ((arcs A A Q).image Prod.swap) ≤ sz (arcs A A Q) := by
    unfold sz
    apply Nat.cast_le.mpr
    exact Finset.card_image_le
  rw [two_mul]
  exact ((sz_mono hs).trans (sz_union _ _)).trans (add_le_add le_rfl hi)

lemma by_cover [DecidableEq α] {A K : Finset α} {P : α → α → Prop} {b : ℝ}
    (hs : ∀ u a, P u a → P a u) (hb : 0 ≤ b)
    (hc : ∀ u ∈ A, ∀ a ∈ A, P u a → u ∈ K ∨ a ∈ K)
    (hd : ∀ u ∈ A, sz (row A P u) ≤ b) :
    sz (arcs A A P) ≤ 2 * sz K * b := by
  let Q : α → α → Prop := fun u a => P u a ∧ u ∈ K
  have h1 := split_pairs (A := A) (P := P) (Q := Q) (by
    intro u hu a ha h
    exact (hc u hu a ha h).imp (fun t => ⟨h,t⟩) (fun t => ⟨hs u a h,t⟩))
  have h2 : arcs A A Q ⊆ arcs (A ∩ K) A P := by
    intro e he
    obtain ⟨hu,ha,h,hk⟩ := mem_arcs.mp he
    exact mem_arcs.mpr ⟨mem_inter.mpr ⟨hu,hk⟩,ha,h⟩
  have h3 := (sz_mono h2).trans (row_bound (fun u hu => hd u (mem_inter.mp hu).1))
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (sz_mono inter_subset_right) hb)
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))

/-- A family of disjoint witness sets in a common container. -/
lemma packing [DecidableEq β] {A : Finset α} {W : α → Finset β} {B : Finset β} {t : ℝ}
    (hc : ∀ u ∈ A, W u ⊆ B) (hs : ∀ u ∈ A, t ≤ sz (W u))
    (hj : ∀ u ∈ A, ∀ v ∈ A, ∀ x ∈ W u, x ∈ W v → u = v) :
    sz A * t ≤ sz B := by
  have hpair : (A : Set α).PairwiseDisjoint W := by
    intro u hu v hv hne
    exact disjoint_left.mpr (fun _ hx hy => hne (hj u hu v hv _ hx hy))
  have hsub : A.biUnion W ⊆ B := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    exact hc u hu hx
  refine (mass hs).trans (le_trans ?_ (sz_mono hsub))
  unfold sz
  rw [card_biUnion hpair, Nat.cast_sum]

/-- A numerical form of the final quadratic estimates. -/
lemma quadratic {n b s t c : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (ht : b < t) (hct : c < t * (t-b)) (h : n * (n - b * s) ≤ c * s^2) :
    n ≤ t * s := by
  by_contra! hn
  have h1 : t * s * (t * s - b * s) ≤ n * (n - b * s) := by
    have hu : 0 ≤ t * s - b * s := sub_nonneg.mpr (by gcongr)
    exact mul_le_mul hn.le (by linarith) hu (by nlinarith)
  have h2 := mul_lt_mul_of_pos_right hct (sq_pos_of_pos hs)
  linarith

end Counts

section Geometry
variable {V : Type u} [MetricSpace V] {X T : Finset V} {d r : ℝ}

def Dia (T : Finset V) (d : ℝ) : Prop :=
  ∀ u ∈ T, ∀ a ∈ T, dist u a ≤ 2 * d

lemma Dia.sub {X T : Finset V} {d : ℝ} (h : Dia T d) (hx : X ⊆ T) :
    Dia X d := fun u hu a ha => h u (hx hu) a (hx ha)

def short (T : Finset V) (d : ℝ) (u : V) :=
  T.filter fun x => 0 < dist u x ∧ dist u x < d
def mid (T : Finset V) (d : ℝ) (u : V) :=
  T.filter fun x => d < dist u x ∧ dist u x < 2 * d
def miss (T : Finset V) (d : ℝ) (u : V) :=
  T.filter fun x => dist u x ≠ d

@[simp] lemma mem_short {u x : V} :
    x ∈ short T d u ↔ x ∈ T ∧ 0 < dist u x ∧ dist u x < d := mem_filter
@[simp] lemma mem_mid {u x : V} :
    x ∈ mid T d u ↔ x ∈ T ∧ d < dist u x ∧ dist u x < 2*d := mem_filter
@[simp] lemma mem_miss {u x : V} :
    x ∈ miss T d u ↔ x ∈ T ∧ dist u x ≠ d := mem_filter

lemma miss_sub {u : V} (h : X ⊆ T) : miss X d u ⊆ miss T d u :=
  fun _ hx => mem_miss.mpr ⟨h (mem_miss.mp hx).1,(mem_miss.mp hx).2⟩

def Same (d : ℝ) (L : Set V) (a b : V) := dist a b = d ∧ line a b = L
lemma Same.rev {u a : V} {L : Set V} (h : Same d L u a) : Same d L a u :=
  ⟨(dist_comm a u).trans h.1, (line_comm a u).trans h.2⟩
lemma Same.ne {u a : V} {L : Set V} (h : Same d L u a) (hd : 0 < d) : u ≠ a :=
  dist_pos.mp (h.1.symm ▸ hd : 0 < dist u a)
lemma Same.left {u a : V} {L : Set V} (h : Same d L u a) : u ∈ L :=
  h.2 ▸ left_mem u a
lemma Same.right {u a : V} {L : Set V} (h : Same d L u a) : a ∈ L :=
  h.rev.left
lemma Same.col {u a x : V} {L : Set V} (h : Same d L u a) (hx : x ∈ L) :
    C (dist u x) (dist a x) d := by
  have hx' : x ∈ line u a := h.2.symm ▸ hx
  rwa [mem_line, h.1] at hx'
lemma Same.fork [Fintype V] {u a b : V} {L : Set V} (ha : Same d L u a) (hb : Same d L u b)
    (hd : 0 < d) (hn : a ≠ b) : dist a b = 2 * d :=
  two_gen hd ha.1 hb.1 (ha.2.trans hb.2.symm) hn

lemma unit_col {a b x : V} (_hd : 0 < d) (hab : dist a b = d)
    (hax : dist a x = d) (hbx : dist b x = 2*d) : x ∈ line a b := by
  rw [mem_line,hab,hax,hbx]
  unfold C
  right; right; linarith

lemma unit_off {a b x : V} (hab : dist a b = d) (hax : dist a x = d)
    (hb : 0 < dist b x) (hb' : dist b x < 2*d) : x ∉ line a b := by
  rw [mem_line,hab,hax]
  rintro (h|h|h) <;> linarith

/-- A retained pair must pass the test in both directions. -/
def keep (d : ℝ) (test : V → V → Prop) (u a : V) :=
  dist u a = d ∧ test u a ∧ test a u
lemma keep_rev {test : V → V → Prop} {u a : V} (h : keep d test u a) :
    keep d test a u := ⟨(dist_comm a u).trans h.1,h.2.2,h.2.1⟩

lemma keep_lower {test : V → V → Prop} {b c : ℝ}
    (he : ∀ u ∈ X, sz (miss X d u) ≤ b)
    (ht : ∀ u ∈ X, sz (X.filter fun a => ¬test u a) ≤ c) :
    sz X * (sz X - (b + 2 * c)) ≤ sz (arcs X X (keep d test)) := by
  let E : V → V → Prop := fun u a => dist u a ≠ d
  let P : V → V → Prop := fun u a => ¬test u a
  let Q : V → V → Prop := fun u a => P u a ∨ P a u
  have e := row_bound (X := X) (Y := X) (P := E) (b := b) (by
    intro u hu
    refine (sz_mono ?_).trans (he u hu)
    exact fun x hx => mem_miss.mpr (mem_row.mp hx))
  have p := row_bound (X := X) (Y := X) (P := P) (b := c) (by
    intro u hu
    refine (sz_mono ?_).trans (ht u hu)
    exact fun x hx => mem_filter.mpr (mem_row.mp hx))
  have q := split_pairs (A := X) (P := Q) (Q := P) (fun _ _ _ _ h => h)
  have sub : X ×ˢ X ⊆ arcs X X (keep d test) ∪ (arcs X X E ∪ arcs X X Q) := by
    rintro ⟨u,a⟩ h
    obtain ⟨hu,ha⟩ := mem_product.mp h
    by_cases hd : dist u a = d
    · by_cases hw : test u a ∧ test a u
      · exact mem_union_left _ (mem_arcs.mpr ⟨hu,ha,hd,hw⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_arcs.mpr ⟨hu,ha,not_and_or.mp hw⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_arcs.mpr ⟨hu,ha,hd⟩))
  have h := ((sz_mono sub).trans (sz_union _ _)).trans (add_le_add le_rfl (sz_union _ _))
  have heq : sz (X ×ˢ X) = sz X * sz X := by simp only [sz,card_product,Nat.cast_mul]
  rw [heq] at h
  linarith only [h,e,p,q]

variable [Fintype V]

/-- A convenient scale, chosen at the end of the proof. -/
structure Budget (V : Type u) [MetricSpace V] [Fintype V] (D : Finset ℝ) (r : ℝ) : Prop where
  one : 1 ≤ r
  values : ∀ u a : V, u ≠ a → dist u a ∈ D
  distances : sz D ≤ r^2
  lines : sz (linesF V) ≤ r^4
  both : sz D * sz (linesF V) ≤ r^4

variable {D : Finset ℝ}
lemma Budget.pos (B : Budget V D r) : 0 < r := zero_lt_one.trans_le B.one
lemma Budget.matching (B : Budget V D r) (hd : 0 < d) (h : Dia X d) :
    MatchBound X d (6*r^2) := by
  have h1 : 1 ≤ r^2 := one_le_pow₀ B.one
  have h2 : ((CCExt.lines V).ncard : ℝ) ≤ r^4 := by rw [← card_linesF]; exact B.lines
  have h3 : (D.card : ℝ) ≤ r^2 := B.distances
  exact cor4 (m := 4*r^4) B.values (by linarith [show 0 ≤ r^4 by positivity])
    (by positivity) (by ring) (by linarith) hd h

lemma by_line {P : V → V → Prop} {b : ℝ}
    (hne : ∀ u ∈ X, ∀ a ∈ X, P u a → u ≠ a)
    (hc : ∀ L : Set V, sz (arcs X X fun u a => P u a ∧ line u a = L) ≤ b) :
    sz (arcs X X P) ≤ sz (linesF V) * b := by
  apply card_le_real (t := linesF V) (f := fun e : V × V => line e.1 e.2)
  · intro e he
    obtain ⟨hu,ha,h⟩ := mem_arcs.mp he
    exact mem_linesF (hne _ hu _ ha h)
  · intro L _
    refine (sz_mono ?_).trans (hc L)
    intro e he
    obtain ⟨he,hl⟩ := mem_filter.mp he
    obtain ⟨hu,ha,h⟩ := mem_arcs.mp he
    exact mem_arcs.mpr ⟨hu,ha,h,hl⟩

lemma Budget.line_bound (B : Budget V D r) {P : V → V → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hne : ∀ u ∈ X, ∀ a ∈ X, P u a → u ≠ a)
    (hf : ∀ L : Set V, sz (arcs X X fun u a => P u a ∧ line u a = L) ≤ c * r^2) :
    sz (arcs X X P) ≤ c * (r^3)^2 := by
  refine (by_line hne hf).trans ?_
  calc
    _ ≤ r^4 * (c * r^2) := mul_le_mul_of_nonneg_right B.lines (by positivity)
    _ = _ := by ring

lemma same_cover (B : Budget V D r) (hd : 0 < d) (h : Dia X d) {L : Set V}
    {P : V → V → Prop} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ u a, P u a → P a u) (he : ∀ u a, P u a → Same d L u a)
    (hg : ∀ u ∈ X, sz (row X P u) ≤ b) :
    sz (arcs X X P) ≤ 24 * b * r^2 := by
  obtain ⟨K,hK,hcov⟩ := exists_cover (B.matching hd h) hd L
  have c := by_cover (K := K) hs hb (fun u hu a ha e =>
    hcov u hu a ha (he u a e).1 (he u a e).2) hg
  have hk : sz K ≤ 2 * (6 * r^2) := hK
  linarith only [c,mul_le_mul_of_nonneg_right hk hb]

end Geometry
end Sharp
