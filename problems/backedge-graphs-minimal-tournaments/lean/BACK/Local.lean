import Mathlib

/-! Local colouring: a graph whose edges lie in the hyperedges of a hypergraph with no short Berge
cycle is `q`-colourable on small sets, if each hyperedge is. (Proof of Lemma 5, by removing a leaf
hyperedge instead of using blocks.) -/

namespace BACK

variable {V ι : Type*}

/-- A Berge cycle of length `j + 2` (consecutive vertices distinct, all hyperedges distinct). -/
def IsCycle (S : ι → Set V) (j : ℕ) (v : Fin (j + 2) → V) (i : Fin (j + 2) → ι) : Prop :=
  (∀ l, v l ≠ v (l + 1)) ∧ Function.Injective i ∧ ∀ l, v l ∈ S (i l) ∧ v (l + 1) ∈ S (i l)

/-- No Berge cycle of length between `2` and `g`. -/
def NoShortCycle (S : ι → Set V) (g : ℕ) : Prop :=
  ∀ j, j + 2 ≤ g → ∀ v i, ¬ IsCycle S j v i

theorem fin_succ_val {j : ℕ} (l : Fin (j + 2)) :
    ((l + 1).val = l.val + 1 ∧ l.val < j + 1) ∨ ((l + 1).val = 0 ∧ l.val = j + 1) := by
  rcases Nat.lt_or_ge l.val (j + 1) with h | h
  · left; refine ⟨?_, h⟩
    rw [Fin.val_add_one_of_lt]; exact Fin.lt_def.2 (by simpa using h)
  · right
    have e : l = Fin.last (j + 1) := Fin.ext (by simp; omega)
    subst e; simp

/-- An infinite non-backtracking walk inside `W` gives a cycle of length at most `|W|`. -/
theorem cycle_of_walk {S : ι → Set V} {W : Finset V} {g : ℕ} (hg : W.card ≤ g)
    (H : NoShortCycle S g) (v : ℕ → V) (i : ℕ → ι) (hW : ∀ n, v n ∈ W)
    (h1 : ∀ n, v n ∈ S (i n)) (h2 : ∀ n, v (n + 1) ∈ S (i n))
    (hv : ∀ n, v n ≠ v (n + 1)) (hi : ∀ n, i n ≠ i (n + 1)) : False := by
  classical
  let P : ℕ → Prop := fun d => 1 ≤ d ∧ ∃ a, v a = v (a + d) ∨ i a = i (a + d)
  have hex : ∃ d, d ≤ W.card ∧ P d := by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (W.card + 1)) (t := W) (by simp) (f := v) (fun n _ => hW n)
    simp only [Finset.mem_range] at hx hy
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ⟨y - x, by omega, by omega, x, Or.inl (by rw [he]; congr 1; omega)⟩
    · exact ⟨x - y, by omega, by omega, y, Or.inl (by rw [← he]; congr 1; omega)⟩
  obtain ⟨d0, hd0, hP0⟩ := hex
  have hP : ∃ d, P d := ⟨d0, hP0⟩
  obtain ⟨hd1, a, ha⟩ := Nat.find_spec hP
  have hmin : ∀ m, m < Nat.find hP → ¬ P m := fun m hm => Nat.find_min hP hm
  have hdle : Nat.find hP ≤ g := (Nat.find_min' hP hP0).trans (hd0.trans hg)
  generalize Nat.find hP = d at *
  have hd2 : 2 ≤ d := by
    by_contra h
    have : d = 1 := by omega
    subst this
    exact ha.elim (hv a) (hi a)
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
  have dv : ∀ x y, x < y → y < x + (j + 2) → v x ≠ v y := by
    intro x y h h' e
    exact hmin (y - x) (by omega) ⟨by omega, x, Or.inl (by rw [e]; congr 1; omega)⟩
  have di : ∀ x y, x < y → y < x + (j + 2) → i x ≠ i y := by
    intro x y h h' e
    exact hmin (y - x) (by omega) ⟨by omega, x, Or.inr (by rw [e]; congr 1; omega)⟩
  -- the common shape of both cases
  have fin : ∀ b, v b ∈ S (i (b + (j + 1))) → False := by
    intro b hb
    refine H j hdle (fun l => v (b + l.val)) (fun l => i (b + l.val)) ⟨?_, ?_, ?_⟩
    · intro l
      dsimp only
      rcases fin_succ_val l with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · exact dv _ _ (by omega) (by omega)
      · exact (dv _ _ (by omega) (by omega)).symm
    · intro x y hxy
      dsimp only at hxy
      by_contra hne
      have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact di _ _ (by omega) (by omega) hxy
      · exact di _ _ (by omega) (by omega) hxy.symm
    · intro l
      dsimp only
      refine ⟨h1 _, ?_⟩
      rcases fin_succ_val l with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · exact h2 (b + l.val)
      · rw [h']; exact hb
  rcases ha with ha | ha
  · exact fin a (by rw [ha]; exact h2 (a + (j + 1)))
  · refine fin (a + 1) ?_
    have : a + 1 + (j + 1) = a + (j + 2) := by omega
    rw [this, ← ha]; exact h2 a

/-- If some hyperedge meets `W` twice, there is a leaf hyperedge. -/
theorem exists_leaf {S : ι → Set V} {W : Finset V} {g : ℕ} (hg : W.card ≤ g)
    (H : NoShortCycle S g)
    (hne : ∃ i, ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x ∈ S i ∧ y ∈ S i) :
    ∃ i, (∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x ∈ S i ∧ y ∈ S i) ∧ ∃ a, ∀ u ∈ W, u ∈ S i → u ≠ a →
      ∀ j, (∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x ∈ S j ∧ y ∈ S j) → u ∈ S j → j = i := by
  classical
  by_contra! hcon
  let A : ι → Prop := fun i => ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x ∈ S i ∧ y ∈ S i
  have step : ∀ s : {i // A i} × V, ∃ t : {i // A i} × V,
      t.2 ∈ W ∧ t.2 ∈ S s.1 ∧ t.2 ≠ s.2 ∧ t.2 ∈ S t.1 ∧ t.1 ≠ s.1 := by
    rintro ⟨⟨i, hi⟩, a⟩
    obtain ⟨u, hu, hui, hua, j, hj, huj, hji⟩ := hcon i hi a
    exact ⟨⟨⟨j, hj⟩, u⟩, hu, hui, hua, huj, fun h => hji (congrArg Subtype.val h)⟩
  choose nxt hn using step
  obtain ⟨i0, hi0⟩ := hne
  let s : ℕ → {i // A i} × V := fun n => Nat.rec (⟨i0, hi0⟩, hi0.choose) (fun _ t => nxt t) n
  have hs : ∀ n, s (n + 1) = nxt (s n) := fun n => rfl
  refine cycle_of_walk hg H (fun n => (s (n + 1)).2) (fun n => ((s (n + 1)).1 : ι)) ?_ ?_ ?_ ?_ ?_
  · intro n; show _; simp only [hs]; exact (hn _).1
  · intro n; show _; simp only [hs]; exact (hn _).2.2.2.1
  · intro n; rw [hs (n + 1)]; exact (hn _).2.1
  · intro n; rw [hs (n + 1)]; exact (hn _).2.2.1.symm
  · intro n; rw [hs (n + 1)]
    exact fun h => (hn (s (n + 1))).2.2.2.2 (Subtype.ext h.symm)

/-- Local colouring lemma. -/
theorem local_colouring {S : ι → Set V} {g q : ℕ} (hq : 0 < q) (H : NoShortCycle S g)
    (G : SimpleGraph V) (hG : ∀ u v, G.Adj u v → ∃ i, u ∈ S i ∧ v ∈ S i)
    (hc : ∀ i, ∃ c : V → Fin q, ∀ u ∈ S i, ∀ v ∈ S i, G.Adj u v → c u ≠ c v) :
    ∀ n, ∀ W : Finset V, W.card = n → n ≤ g →
      ∃ c : V → Fin q, ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → c u ≠ c v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW hn
  by_cases hne : ∃ i, ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x ∈ S i ∧ y ∈ S i
  swap
  · refine ⟨fun _ => ⟨0, hq⟩, fun u hu v hv huv => absurd ?_ hne⟩
    obtain ⟨i, h1, h2⟩ := hG u v huv
    exact ⟨i, u, hu, v, hv, huv.ne, h1, h2⟩
  obtain ⟨i, ⟨x, hx, y, hy, hxy, hxi, hyi⟩, a, hleaf⟩ := exists_leaf (hW.le.trans hn) H hne
  let W' := W.filter (fun u => u ∈ S i → u = a)
  have hlt : W'.card < W.card := by
    apply Finset.card_lt_card
    refine Finset.filter_ssubset.2 ?_
    by_cases hxa : x = a
    · exact ⟨y, hy, fun h => hxy (hxa.trans (h hyi).symm)⟩
    · exact ⟨x, hx, fun h => hxa (h hxi)⟩
  obtain ⟨c', hc'⟩ := ih W'.card (hW ▸ hlt) W' rfl (by omega)
  obtain ⟨ci, hci⟩ := hc i
  let π : Equiv.Perm (Fin q) := Equiv.swap (ci a) (c' a)
  have hπ : π (ci a) = c' a := Equiv.swap_apply_left _ _
  let c : V → Fin q := fun u => if u ∈ S i ∧ u ≠ a then π (ci u) else c' u
  have hin : ∀ u, u ∈ S i → c u = π (ci u) := by
    intro u hu
    by_cases h : u = a
    · subst h; simp [c, hπ]
    · simp [c, hu, h]
  have half : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → u ∈ S i → u ≠ a → c u ≠ c v := by
    intro u hu v hv huv hui hua
    obtain ⟨j, h1, h2⟩ := hG u v huv
    have : j = i := hleaf u hu hui hua j ⟨u, hu, v, hv, huv.ne, h1, h2⟩ h1
    subst this
    rw [hin u h1, hin v h2]
    exact fun h => hci u h1 v h2 huv (π.injective h)
  refine ⟨c, fun u hu v hv huv => ?_⟩
  by_cases hu' : u ∈ S i ∧ u ≠ a
  · exact half u hu v hv huv hu'.1 hu'.2
  by_cases hv' : v ∈ S i ∧ v ≠ a
  · exact (half v hv u hu huv.symm hv'.1 hv'.2).symm
  have e1 : c u = c' u := ite_eq_right hu'
  have e2 : c v = c' v := ite_eq_right hv'
  rw [e1, e2]
  refine hc' u (Finset.mem_filter.2 ⟨hu, fun h => ?_⟩) v (Finset.mem_filter.2 ⟨hv, fun h => ?_⟩) huv
  · by_contra h'; exact hu' ⟨h, h'⟩
  · by_contra h'; exact hv' ⟨h, h'⟩

end BACK
