import PTDMAXP.Claw
import PTDMAXP.Defs

/-! # Forests without claw and without induced `P_9` are short linear forests -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {W : Type} {H : SimpleGraph W}

/-- `H[S]` is a disjoint union of paths: `c` numbers the paths, `p` the places on them. -/
def LF (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∃ c p : W → ℕ, (∀ u ∈ S, ∀ v ∈ S, c u = c v → p u = p v → u = v) ∧
    (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ c u = c v ∧ (p u + 1 = p v ∨ p v + 1 = p u)) ∧
    ∀ u ∈ S, ∀ i < p u, ∃ v ∈ S, c v = c u ∧ p v = i

theorem exists_leaf (hH : H.IsAcyclic) {S : Finset W} (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, H.Adj x y → H.Adj x z → y = z := by
  let K := H.induce (S : Set W)
  have hK : K.IsAcyclic := hH.induce _
  obtain ⟨x0, hx0⟩ := hS
  have : Nonempty (S : Set W) := ⟨⟨x0, hx0⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length K
  have key : ∀ w, K.Adj u w → w = p.snd := by
    intro w hadj
    apply hK.eq_snd_of_adj_start hp hadj
    have : ¬(p.cons hadj.symm).IsPath := by grind [Walk.length_cons]
    grind [hp.cons]
  refine ⟨u, u.2, fun y hy z hz hxy hxz => ?_⟩
  have h1 := key ⟨y, hy⟩ hxy
  have h2 := key ⟨z, hz⟩ hxz
  exact congrArg Subtype.val (h1.trans h2.symm)

theorem lf_all (hH : H.IsAcyclic)
    (hdeg : ∀ c x y z, H.Adj c x → H.Adj c y → H.Adj c z → x = y ∨ x = z ∨ y = z) :
    ∀ n (S : Finset W), #S = n → LF H S := by
  intro n
  induction n with
  | zero => intro S hS; rw [card_eq_zero] at hS; subst hS; exact ⟨fun _ => 0, fun _ => 0, by simp⟩
  | succ n ih =>
    intro S hS
    obtain ⟨x, hx, hleaf⟩ := exists_leaf hH (card_pos.1 (by omega : 0 < #S))
    obtain ⟨c, p, h1, h2, h3⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have mem : ∀ u, u ∈ S.erase x ↔ u ≠ x ∧ u ∈ S := fun u => mem_erase
    simp only [mem] at h1 h2 h3
    have irr : ∀ u, ¬ H.Adj u u := fun u => H.loopless.irrefl u
    by_cases hy : ∃ y ∈ S, H.Adj x y
    · obtain ⟨y, hyS, hxy⟩ := hy
      have hyx : y ≠ x := hxy.ne.symm
      have hx' : ∀ u ∈ S, H.Adj x u ↔ u = y :=
        fun u hu => ⟨fun h => hleaf u hu y hyS h hxy, fun h => h ▸ hxy⟩
      have hx'' : ∀ u ∈ S, H.Adj u x ↔ u = y := fun u hu => by rw [H.adj_comm, hx' u hu]
      by_cases hv : ∃ v ∈ S, v ≠ x ∧ c v = c y ∧ p v = p y + 1
      · obtain ⟨v, hvS, hvx, hvc, hvp⟩ := hv
        have hp0 : p y = 0 := by
          by_contra hne
          obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 y ⟨hyx, hyS⟩ (p y - 1) (by omega)
          have a1 := (h2 y ⟨hyx, hyS⟩ v ⟨hvx, hvS⟩).2 ⟨hvc.symm, by omega⟩
          have a2 := (h2 y ⟨hyx, hyS⟩ w ⟨hwx, hwS⟩).2 ⟨hwc.symm, by omega⟩
          rcases hdeg y x v w hxy.symm a1 a2 with h | h | h
          · exact hvx h.symm
          · exact hwx h.symm
          · subst h; omega
        refine ⟨fun u => if u = x then c y else c u,
          fun u => if u = x then 0 else if c u = c y then p u + 1 else p u, ?_, ?_, ?_⟩
        · intro u hu v hv
          by_cases e : u = x <;> by_cases e' : v = x <;> simp only [e, e', ite_true, ite_false]
          · simp
          · intro h; simp [← h]
          · intro h; simp [h]
          · intro h h'
            refine h1 u ⟨e, hu⟩ v ⟨e', hv⟩ h ?_
            rw [h] at h'
            split_ifs at h' <;> omega
        · intro u hu v hv
          by_cases e : u = x <;> by_cases e' : v = x <;> simp only [e, e', ite_true, ite_false]
          · simp
          · rw [hx' v hv]
            constructor
            · rintro rfl; simp [hp0]
            · rintro ⟨h, h'⟩
              rw [ite_eq_left h.symm] at h'
              exact h1 v ⟨e', hv⟩ y ⟨hyx, hyS⟩ h.symm (by omega)
          · rw [hx'' u hu]
            constructor
            · rintro rfl; simp [hp0]
            · rintro ⟨h, h'⟩
              rw [ite_eq_left h] at h'
              exact h1 u ⟨e, hu⟩ y ⟨hyx, hyS⟩ h (by omega)
          · rw [h2 u ⟨e, hu⟩ v ⟨e', hv⟩]
            constructor
            · rintro ⟨h, h'⟩
              refine ⟨h, ?_⟩
              rw [h]; split_ifs <;> omega
            · rintro ⟨h, h'⟩
              refine ⟨h, ?_⟩
              rw [h] at h'; split_ifs at h' <;> omega
        · intro u hu i hi
          by_cases e : u = x
          · simp [e] at hi
          · simp only [e, ite_false] at hi ⊢
            by_cases hc : c u = c y
            · rw [ite_eq_left hc] at hi
              by_cases hi0 : i = 0
              · exact ⟨x, hx, by simp [hc, hi0]⟩
              · by_cases hi1 : i = p u + 1
                · omega
                · obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 u ⟨e, hu⟩ (i - 1) (by omega)
                  exact ⟨w, hwS, by simp [hwx, hwc], by simp [hwx, hwc, hc]; omega⟩
            · rw [ite_eq_right hc] at hi
              obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 u ⟨e, hu⟩ i hi
              exact ⟨w, hwS, by simp [hwx, hwc], by simp [hwx, hwc, hc, hwp]⟩
      · push Not at hv
        refine ⟨fun u => if u = x then c y else c u,
          fun u => if u = x then p y + 1 else p u, ?_, ?_, ?_⟩
        · intro u hu v hv'
          by_cases e : u = x <;> by_cases e' : v = x <;> simp only [e, e', ite_true, ite_false]
          · simp
          · intro h h'; exact absurd h'.symm (hv v hv' e' h.symm)
          · intro h h'; exact absurd h' (hv u hu e h)
          · exact h1 u ⟨e, hu⟩ v ⟨e', hv'⟩
        · intro u hu v hv'
          by_cases e : u = x <;> by_cases e' : v = x <;> simp only [e, e', ite_true, ite_false]
          · simp
          · rw [hx' v hv']
            constructor
            · rintro rfl; simp
            · rintro ⟨h, h' | h'⟩
              · obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 v ⟨e', hv'⟩ (p y + 1) (by omega)
                exact absurd hwp (hv w hwS hwx (hwc.trans h.symm))
              · exact h1 v ⟨e', hv'⟩ y ⟨hyx, hyS⟩ h.symm (by omega)
          · rw [hx'' u hu]
            constructor
            · rintro rfl; simp
            · rintro ⟨h, h' | h'⟩
              · exact h1 u ⟨e, hu⟩ y ⟨hyx, hyS⟩ h (by omega)
              · obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 u ⟨e, hu⟩ (p y + 1) (by omega)
                exact absurd hwp (hv w hwS hwx (hwc.trans h))
          · exact h2 u ⟨e, hu⟩ v ⟨e', hv'⟩
        · intro u hu i hi
          by_cases e : u = x
          · simp only [e, ite_true] at hi ⊢
            by_cases hi1 : i = p y
            · exact ⟨y, hyS, by simp [hyx], by simp [hyx, hi1]⟩
            · obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 y ⟨hyx, hyS⟩ i (by omega)
              exact ⟨w, hwS, by simp [hwx, hwc], by simp [hwx, hwp]⟩
          · simp only [e, ite_false] at hi ⊢
            obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 u ⟨e, hu⟩ i hi
            exact ⟨w, hwS, by simp [hwx, hwc], by simp [hwx, hwp]⟩
    · push Not at hy
      have hC : ∀ u ∈ S, c u ≠ S.sup c + 1 := fun u hu => by
        have := le_sup (f := c) hu; omega
      refine ⟨fun u => if u = x then S.sup c + 1 else c u,
        fun u => if u = x then 0 else p u, ?_, ?_, ?_⟩
      · intro u hu v hv'
        by_cases e : u = x <;> by_cases e' : v = x <;> simp only [e, e', ite_true, ite_false]
        · simp
        · intro h; exact absurd h.symm (hC v hv')
        · intro h; exact absurd h (hC u hu)
        · exact h1 u ⟨e, hu⟩ v ⟨e', hv'⟩
      · intro u hu v hv'
        by_cases e : u = x <;> by_cases e' : v = x <;> simp only [e, e', ite_true, ite_false]
        · simp
        · exact iff_of_false (hy v hv') fun h => hC v hv' h.1.symm
        · exact iff_of_false (fun h => hy u hu h.symm) fun h => hC u hu h.1
        · exact h2 u ⟨e, hu⟩ v ⟨e', hv'⟩
      · intro u hu i hi
        by_cases e : u = x
        · simp [e] at hi
        · simp only [e, ite_false] at hi ⊢
          obtain ⟨w, ⟨hwx, hwS⟩, hwc, hwp⟩ := h3 u ⟨e, hu⟩ i hi
          exact ⟨w, hwS, by simp [hwx, hwc], by simp [hwx, hwp]⟩

theorem short_of_lf [Fintype W] (h : LF H univ) (h9 : ¬ (pathGraph 9).IsIndContained H) :
    ShortLinearForest H := by
  obtain ⟨c, p, h1, h2, h3⟩ := h
  simp only [mem_univ, true_and, true_implies] at h1 h2 h3
  have hp : ∀ u, p u < 8 := by
    intro u
    by_contra hu
    have : ∀ i : Fin 9, ∃ v, c v = c u ∧ p v = i := by
      intro i
      by_cases e : i.val = p u
      · exact ⟨u, rfl, e.symm⟩
      · exact h3 u i (by omega)
    choose v hv using this
    refine h9 ⟨⟨⟨v, fun i j hij => ?_⟩, ?_⟩⟩
    · have a := (hv i).2; have b := (hv j).2
      rw [hij] at a
      exact Fin.ext (a.symm.trans b)
    · intro i j
      change H.Adj (v i) (v j) ↔ _
      rw [h2, (hv i).1, (hv j).1, (hv i).2, (hv j).2, pathGraph_adj]
      simp
  let I := (univ : Finset W).image c
  let e := I.equivFin
  have hc : ∀ u, c u ∈ I := fun u => mem_image_of_mem _ (mem_univ _)
  let l : Fin #I → ℕ := fun i => (univ.filter fun u => c u = e.symm i).sup fun u => p u + 1
  have hl : ∀ u, p u < l (e ⟨c u, hc u⟩) := fun u =>
    Finset.le_sup (f := fun u => p u + 1) (by simp : u ∈ univ.filter fun v => c v = e.symm (e ⟨c u, hc u⟩))
  let f : W → Σ i, Fin (l i) := fun u => ⟨e ⟨c u, hc u⟩, ⟨p u, hl u⟩⟩
  have f1 : ∀ u v, (f u).1 = (f v).1 ↔ c u = c v := fun u v => by simp [f]
  have fb : Function.Bijective f := by
    constructor
    · intro u v huv
      have a1 := (f1 u v).1 (congrArg Sigma.fst huv)
      refine h1 u v a1 ?_
      have : ∀ x y : Σ i, Fin (l i), x = y → x.2.val = y.2.val := by rintro x y rfl; rfl
      exact this _ _ huv
    · rintro ⟨i, j⟩
      obtain ⟨u, hu, hj⟩ := Finset.lt_sup_iff.1 j.2
      simp only [mem_filter, mem_univ, true_and] at hu
      have : ∃ v, c v = c u ∧ p v = j := by
        by_cases e : j.val = p u
        · exact ⟨u, rfl, e.symm⟩
        · exact h3 u j (by omega)
      obtain ⟨v, v1, v2⟩ := this
      refine ⟨v, ?_⟩
      have hi : e ⟨c v, hc v⟩ = i := by
        exact (Equiv.eq_symm_apply e).1 (Subtype.ext (v1.trans hu))
      have : ∀ (a : Fin #I) (x : Fin (l a)), a = i → x.val = j → (⟨a, x⟩ : Σ i, Fin (l i)) = ⟨i, j⟩ := by
        rintro a x rfl h; rw [Fin.ext h]
      exact this _ _ hi v2
  refine ⟨#I, l, fun i => Finset.sup_le fun u _ => hp u, ⟨⟨Equiv.ofBijective f fb, ?_⟩⟩⟩
  intro u v
  change (f u).1 = (f v).1 ∧ _ ↔ _
  rw [f1, h2]
  rfl

theorem short_contained {k : ℕ} {l : Fin k → ℕ} (hl : ∀ i, l i ≤ 8) :
    (pathUnion l).IsIndContained (eightPaths (max k 1)) := by
  refine ⟨⟨⟨fun x => ⟨Fin.castLE (le_max_left _ _) x.1, Fin.castLE (hl x.1) x.2⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    simp only [Sigma.mk.injEq, Fin.castLE_inj] at h
    obtain ⟨rfl, h⟩ := h
    simpa using h
  · rintro ⟨i, x⟩ ⟨j, y⟩
    change (Fin.castLE (le_max_left k 1) i = Fin.castLE (le_max_left k 1) j ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)) ↔
      (i = j ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val))
    rw [Fin.castLE_inj]

/-- The published question for forests follows from Theorem 6. -/
theorem forestStatement_of (h6 : Theorem6) : ForestStatement := by
  intro n hn W _ H hH
  cases nonempty_fintype W
  constructor
  · intro hnoc
    by_cases h9 : (pathGraph 9).IsIndContained H
    · exact absurd hnoc (corollary2General n hn W H h9)
    refine short_of_lf (lf_all hH ?_ _ univ rfl) h9
    intro c x y z hx hy hz
    by_contra hne
    push Not at hne
    have tri : ∀ a b, H.Adj c a → H.Adj c b → ¬ H.Adj a b := fun a b ha hb hab =>
      hH.cliqueFree le_rfl {c, a, b} (is3Clique_triple_iff.2 ⟨ha, hb, hab⟩)
    exact not_noc_of_claw hx hy hz hne.1 hne.2.1 hne.2.2 (tri _ _ hx hy) (tri _ _ hx hz)
      (tri _ _ hy hz) hn hnoc
  · rintro ⟨k, l, hl, ⟨e⟩⟩
    obtain ⟨c, hc⟩ := h6 n (max k 1) hn (le_max_right _ _)
    refine ⟨c, fun V _ G hG => hc V G ⟨fun h => hG.1 ?_, hG.2⟩⟩
    exact (IsIndContained.trans ⟨e.toEmbedding⟩ (short_contained hl)).trans h

end PTDMAXP
