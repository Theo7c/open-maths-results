import Sharp.Fork

/-! Covering retained unit generators in the aspect-ratio-two case.
See the attribution and finite thresholds in Section 4 of PROOF.md. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

variable {Y Z : Finset V} {u : V}

/-- K and E are fixed for each point before choosing any retained edges. -/
structure Control (Y : Finset V) (d r : ℝ) (u : V) (K E : Finset V) : Prop where
  small : sz K ≤ 3*r
  size : sz E ≤ 8*r^2
  sub : E ⊆ Y
  hit : ∀ a ∈ Y, a ∉ E → dist u a = d → ∀ z ∈ Y, ∀ w ∈ Y,
    Same d (line u a) z w → dist u z = 2*d → z ∈ K ∨ w ∈ E

lemma not_miss {x a : V} (ha : a ∈ Y) (hn : a ∉ miss Y d x) : dist x a = d := by
  by_contra ne
  exact hn (mem_miss.mpr ⟨ha,ne⟩)

lemma witness_contra {a z w x : V} (hd : 0 < d) (g : Same d (line u a) z w)
    (hua : dist u a = d) (hux : dist u x = d) (hax : dist x a = d)
    (hwx : dist x w = d) (hzx : dist z x = 2*d) : False := by
  have hx := unit_col hd g.rev.1 ((dist_comm w x).trans hwx) hzx
  rw [g.rev.2] at hx
  rw [dist_comm] at hax
  exact unit_off hua hux (by linarith) (by linarith) hx

lemma controls (A : Aspect Y d r) (hd : 0 < d) (hr : 1 ≤ r)
    (hm : ∀ a ∈ Y, sz (miss Y d a) ≤ 4*r^2)
    (hu : u ∈ Y) (hu' : Repeats Y d u ∨ sz (diamNbr Y d u) ≤ r) :
    ∃ K E : Finset V, Control Y d r u K E := by
  rcases hu' with ⟨v,hv,x,hx,y,hy,huv,g,ux,uy⟩ | h
  · let K := insert v (mid Y d x ∪ mid Y d y)
    let E := miss Y d x ∪ miss Y d y
    have e : Same (2*d) (line u v) u v := ⟨huv,rfl⟩
    obtain ⟨hux,huy⟩ := A.midpoint hu hx hy g e.left ux uy
    refine ⟨K,E,?_,?_,?_,?_⟩
    · have hi : sz K ≤ sz (mid Y d x ∪ mid Y d y) + 1 := by
        unfold K sz
        exact_mod_cast card_insert_le v (mid Y d x ∪ mid Y d y)
      exact hi.trans ((add_le_add ((sz_union _ _).trans
        (add_le_add (A.inter _ hx) (A.inter _ hy))) le_rfl).trans (by linarith))
    · exact (sz_union _ _).trans ((add_le_add (hm _ hx) (hm _ hy)).trans (by linarith))
    · exact union_subset (filter_subset _ _) (filter_subset _ _)
    · intro a ha hna hua z hz w hw f huz
      by_contra! hbad
      have ne : z ≠ v := fun h => hbad.1 (mem_insert.mpr (.inl h))
      have hoff := A.off hd hu hv hz e huz ne
      have hz' : z ∉ mid Y d x ∪ mid Y d y :=
        fun h => hbad.1 (mem_insert.mpr (.inr h))
      have aux : ∀ t ∈ Y, dist u t = d → z ∉ mid Y d t →
          a ∉ miss Y d t → w ∉ miss Y d t → d < dist z t → False := by
        intro t ht hut hmt hat hwt hzt
        have h2 : dist z t = 2*d := by
          rcases (A.dia _ hz _ ht).eq_or_lt with h2|h2
          · exact h2
          · apply False.elim
            apply hmt
            rw [mem_mid,dist_comm t z]
            exact ⟨hz,hzt,h2⟩
        exact witness_contra hd f hua hut (not_miss ha hat) (not_miss hw hwt) h2
      rcases A.either_far hz hx hy g hoff with hfar|hfar
      · exact aux x hx hux (fun h => hz' (mem_union_left _ h))
          (fun h => hna (mem_union_left _ h)) (fun h => hbad.2 (mem_union_left _ h)) hfar
      · exact aux y hy huy (fun h => hz' (mem_union_right _ h))
          (fun h => hna (mem_union_right _ h)) (fun h => hbad.2 (mem_union_right _ h)) hfar
  · refine ⟨diamNbr Y d u,∅,by linarith,?_,empty_subset _,?_⟩
    · simp only [sz,card_empty,Nat.cast_zero]; positivity
    · intro a _ _ _ z hz w _ _ huz
      exact .inl (mem_diamNbr.mpr ⟨hz,huz⟩)

def passes (Y : Finset V) (d r : ℝ) (E : V → Finset V) (u a : V) :=
  a ∉ E u ∧ sz (miss Y d a ∩ E u) ≤ r

lemma exclusions {K : Finset V} {E : V → Finset V} (hz : Z ⊆ Y)
    (hr : 1 ≤ r) (hm : ∀ a ∈ Y, sz (miss Y d a) ≤ 4*r^2)
    (h : Control Y d r u K (E u)) :
    sz (Z.filter fun a => ¬ passes Y d r E u a) ≤ 40*r^3 := by
  let P : V → V → Prop := fun a b => dist a b ≠ d
  have hsum : ∑ a ∈ Z, sz (row (E u) P a) ≤ 32*r^3 * r := by
    rw [row_flip]
    have hp : ∀ b ∈ E u, sz (row Z (fun b a => P a b) b) ≤ 4*r^2 := by
      intro b hb
      refine (sz_mono ?_).trans (hm b (h.sub hb))
      intro a ha
      obtain ⟨ha,he⟩ := mem_row.mp ha
      exact mem_miss.mpr ⟨hz ha,by rw [dist_comm]; exact he⟩
    exact (total hp).trans ((mul_le_mul_of_nonneg_right h.size (by positivity)).trans
      (by apply le_of_eq; ring))
  let Q : V → Prop := fun a => r < sz (row (E u) P a)
  have hcnt : sz (Z.filter Q) ≤ 32*r^3 :=
    count_high (fun _ _ => sz0 _) (by linarith) hsum (fun _ _ hq => le_of_lt hq)
  have sub : (Z.filter fun a => ¬ passes Y d r E u a) ⊆ E u ∪ Z.filter Q := by
    intro a ha
    obtain ⟨ha,hna⟩ := mem_filter.mp ha
    by_cases he : a ∈ E u
    · exact mem_union_left _ he
    have heq : miss Y d a ∩ E u = row (E u) P a := by
      ext b
      simp only [mem_row,mem_inter,mem_miss,P]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h' => ⟨⟨h.sub h'.1,h'.2⟩,h'.1⟩⟩
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨ha,lt_of_not_ge fun hh => hna ⟨he,?_⟩⟩
    rwa [heq]
  have h2 : r^2 ≤ r^3 := pow_le_pow_right₀ hr (by decide)
  exact ((sz_mono sub).trans (sz_union _ _)).trans ((add_le_add h.size hcnt).trans (by linarith))


def chosen (Y : Finset V) (d r : ℝ) (E : V → Finset V) (L : Set V) (u a : V) :=
  keep d (passes Y d r E) u a ∧ line u a = L

variable {E K : V → Finset V}

lemma chosen.same {u a : V} (h : chosen Y d r E L u a) : Same d L u a :=
  ⟨h.1.1,h.2⟩
lemma chosen.rev {u a : V} (h : chosen Y d r E L u a) : chosen Y d r E L a u :=
  ⟨keep_rev h.1,(line_comm _ _).trans h.2⟩

lemma chosen.hit {u a z w : V} (e : chosen Y d r E L u a)
    (C : Control Y d r u (K u) (E u)) (ha : a ∈ Y) (hz : z ∈ Y) (hw : w ∈ Y)
    (g : chosen Y d r E L z w) (huz : dist u z = 2*d) :
    z ∈ K u ∨ w ∈ E u :=
  C.hit a ha e.1.2.1.1 e.1.1 z hz w hw ⟨g.1.1,g.2.trans e.2.symm⟩ huz

lemma chosen_cover (A : Aspect Y d r) (hd : 0 < d) (hr : 1 ≤ r)
    {u a : V} (hu : u ∈ Y) (ha : a ∈ Y) (e : chosen Y d r E L u a)
    (C : Control Y d r u (K u) (E u)) :
    ∃ H : Finset V, sz H ≤ 6*r ∧ ∀ z ∈ Y, ∀ w ∈ Y,
      chosen Y d r E L z w → z ∈ H ∨ w ∈ H := by
  let H := ({u,a} : Finset V) ∪ (K u ∪ (miss Y d a ∩ E u))
  have hs : sz H ≤ 2 + (3*r+r) := (sz_union _ _).trans
    (add_le_add (sz_two _ _) ((sz_union _ _).trans (add_le_add C.small e.1.2.1.2)))
  have aux : ∀ z ∈ Y, ∀ w ∈ Y, chosen Y d r E L z w → dist u z = 2*d →
      dist u w = d → z ∈ H ∨ w ∈ H := by
    intro z hz w hw g huz huw
    rcases e.hit C ha hz hw g huz with hk|hE
    · exact .inl (mem_union_right _ (mem_union_left _ hk))
    have hne : dist a w ≠ d := by
      intro haw
      have hc := e.same.col g.same.right
      rw [huw,haw] at hc
      rcases hc with h|h|h <;> linarith
    exact .inr (mem_union_right _ (mem_union_right _
      (mem_inter.mpr ⟨mem_miss.mpr ⟨hw,hne⟩,hE⟩)))
  refine ⟨H,hs.trans (by linarith),?_⟩
  intro z hz w hw g
  by_cases h1 : z ∈ ({u,a} : Finset V)
  · exact .inl (mem_union_left _ h1)
  by_cases h2 : w ∈ ({u,a} : Finset V)
  · exact .inr (mem_union_left _ h2)
  simp only [mem_insert,mem_singleton,not_or] at h1 h2
  rcases cross_of_ge hd g.same e.same.left
      (A.lo _ hu _ hz (Ne.symm h1.1)) (A.lo _ hu _ hw (Ne.symm h2.1))
      (A.dia _ hu _ hz) (A.dia _ hu _ hw) with h|h
  · exact aux z hz w hw g h.1 h.2
  · exact (aux w hw z hz g.rev h.2 h.1).symm

variable [Fintype V]

lemma chosen_degree (hd : 0 < d) (hr : 1 ≤ r) (hZ : Z ⊆ Y)
    (C : ∀ a ∈ Z, Control Y d r a (K a) (E a)) {a : V} (ha : a ∈ Z) :
    sz (row Z (chosen Y d r E L) a) ≤ 4*r := by
  let R := row Z (chosen Y d r E L) a
  rcases R.eq_empty_or_nonempty with h0|h0
  · change sz R ≤ _
    rw [h0]
    simp only [sz,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨u,hu⟩ := h0
  obtain ⟨hu,e⟩ := mem_row.mp hu
  have hs : R ⊆ insert u (K u) := by
    intro z hz
    obtain ⟨hz,g⟩ := mem_row.mp hz
    by_cases hn : z = u
    · exact mem_insert.mpr (.inl hn)
    have huz := e.same.fork g.same hd (Ne.symm hn)
    have h := e.rev.hit (C u hu) (hZ ha) (hZ hz) (hZ ha) g.rev huz
    exact mem_insert.mpr (.inr (h.resolve_right e.1.2.2.1))
  have hk : sz (insert u (K u)) ≤ sz (K u) + 1 := by
    unfold sz
    exact_mod_cast card_insert_le u (K u)
  exact (sz_mono hs).trans (hk.trans (by linarith [(C u hu).small]))

lemma chosen_count (A : Aspect Y d r) (hd : 0 < d) (hr : 1 ≤ r)
    (hZ : Z ⊆ Y) (C : ∀ a ∈ Z, Control Y d r a (K a) (E a)) (L : Set V) :
    sz (arcs Z Z (chosen Y d r E L)) ≤ 48*r^2 := by
  let G := arcs Z Z (chosen Y d r E L)
  rcases G.eq_empty_or_nonempty with h0|h0
  · change sz G ≤ _
    rw [h0]
    simp only [sz,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨⟨u,a⟩,he⟩ := h0
  obtain ⟨hu,ha,e⟩ := mem_arcs.mp he
  obtain ⟨H,hH,hit⟩ := chosen_cover A hd hr (hZ hu) (hZ ha) e (C u hu)
  have hcov : ∀ z ∈ Z, ∀ w ∈ Z, chosen Y d r E L z w → z ∈ H ∨ w ∈ H :=
    fun z hz w hw => hit z (hZ hz) w (hZ hw)
  have hg := by_cover (fun _ _ h => chosen.rev h) (by linarith : (0:ℝ) ≤ 4*r)
    hcov (fun _ hu => chosen_degree hd hr hZ C hu)
  exact hg.trans (by nlinarith [mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ r)])

lemma final_aspect (A : Aspect Y d r) (B : Budget V D r) (hd : 0 < d)
    (hm : ∀ u ∈ Y, sz (miss Y d u) ≤ 4*r^2)
    (hZ : Z ⊆ Y) (hrep : ∀ u ∈ Z, Repeats Y d u ∨ sz (diamNbr Y d u) ≤ r) :
    sz Z ≤ 85*r^3 := by
  have hr := B.one
  have hpos := B.pos
  choose! K E C using fun u hu => controls A hd hr hm (hZ hu) (hrep u hu)
  have hk := keep_lower (X := Z) (test := passes Y d r E) (d := d)
    (fun u hu => (sz_mono (miss_sub hZ)).trans (hm u (hZ hu)))
    (fun u hu => exclusions hZ hr hm (C u hu))
  have hc : sz (arcs Z Z (keep d (passes Y d r E))) ≤ 48 * (r^3)^2 := by
    apply B.line_bound (by norm_num)
    · intro u _ a _ h
      exact dist_pos.mp (hd.trans_eq h.1.symm)
    · intro L
      exact chosen_count A hd hr hZ C L
  have h2 : r^2 ≤ r^3 := pow_le_pow_right₀ hr (by decide)
  have hlt : sz Z * (sz Z - 84*r^3) ≤ 48 * (r^3)^2 := by
    refine le_trans ?_ (hk.trans hc)
    exact mul_le_mul_of_nonneg_left (by linarith) (sz0 _)
  exact quadratic (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt

lemma aspect_count (A : Aspect X d r) (B : Budget V D r) (hd : 0 < d)
    (hm : ∀ u ∈ X, sz (miss X d u) ≤ 3*r^3) :
    sz X ≤ 100*r^3 := by
  obtain ⟨Y,hy,hc,hm'⟩ := sparse_diameter A B hd hm
  obtain ⟨Z,hz,hc',hr⟩ := sparse_rare (A.sub hy) B hd
  linarith only [hc,hc',final_aspect (A.sub hy) B hd hm' hz hr]

end Sharp
