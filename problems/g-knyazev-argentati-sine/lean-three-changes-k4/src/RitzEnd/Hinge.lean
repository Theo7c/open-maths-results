import RitzEnd.Statement

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

noncomputable section

private def hinge (l : List ℝ) (x : ℝ) : ℝ :=
  (l.map fun a => max (a - x) 0).sum

private theorem hinge_eq_zero (l : List ℝ) (x : ℝ) (h : ∀ a ∈ l, a ≤ x) :
    hinge l x = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change max (a - x) 0 + hinge l x = 0
    rw [max_eq_right (sub_nonpos.mpr (h a (by simp))),
      ih (fun b hb => h b (by simp [hb])), add_zero]

private theorem hinge_at_zero (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) :
    hinge l 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change max (a - 0) 0 + hinge l 0 = a + l.sum
    rw [sub_zero, max_eq_left (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

private theorem hinge_nonneg (l : List ℝ) (x : ℝ) : 0 ≤ hinge l x := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (le_max_right (a - x) 0) ih

private theorem hinge_segment (l : List ℝ) {lo x hi : ℝ} (hl : lo < x) (hh : x < hi)
    (hbreak : ∀ a ∈ l, a ≤ lo ∨ hi ≤ a) :
    hinge l lo - hinge l hi = (hi - lo) * (above l x : ℝ) := by
  induction l with
  | nil => simp [hinge, above]
  | cons a l ih =>
    have ht := ih (fun b hb => hbreak b (by simp [hb]))
    rcases hbreak a (by simp) with ha | ha
    · have hx : ¬ x < a := not_lt_of_ge (ha.trans hl.le)
      have hc : above (a :: l) x = above l x := by simp [above, hx]
      change (max (a - lo) 0 + hinge l lo) - (max (a - hi) 0 + hinge l hi) = _
      rw [hc, max_eq_right (sub_nonpos.mpr ha),
        max_eq_right (sub_nonpos.mpr (ha.trans (hl.trans hh).le))]
      simpa using ht
    · have hx : x < a := hh.trans_le ha
      have hc : above (a :: l) x = above l x + 1 := by simp [above, hx, Nat.add_comm]
      change (max (a - lo) 0 + hinge l lo) - (max (a - hi) 0 + hinge l hi) = _
      rw [hc, Nat.cast_add, Nat.cast_one,
        max_eq_left (sub_nonneg.mpr ((hl.trans hh).le.trans ha)),
        max_eq_left (sub_nonneg.mpr ha)]
      linear_combination ht

/-- If an endpoint difference of a piecewise linear function is positive, one
of the intervals between its breakpoints has a positive contribution. -/
private theorem positive_segment (F G : ℝ → ℝ) (nodes : Finset ℝ) (lo hi : ℝ)
    (h : lo < hi) (hF : 0 < F lo - F hi)
    (segment : ∀ a b, lo ≤ a → a < b → b ≤ hi →
      (∀ v ∈ nodes, v ≤ a ∨ b ≤ v) →
      F a - F b = (b - a) * G ((a + b) / 2)) :
    ∃ x, lo < x ∧ x < hi ∧ 0 < G x := by
  classical
  induction nodes using Finset.induction_on generalizing lo hi with
  | empty =>
    have he := segment lo hi le_rfl h le_rfl (by simp)
    exact ⟨(lo + hi) / 2, by linarith, by linarith,
      pos_of_mul_pos_right (he ▸ hF) (sub_nonneg.mpr h.le)⟩
  | @insert v nodes hv ih =>
    by_cases hvlo : v ≤ lo
    · apply ih lo hi h hF
      intro a b ha hab hb hn
      apply segment a b ha hab hb
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (hvlo.trans ha)
      · exact hn w hw
    by_cases hvhi : hi ≤ v
    · apply ih lo hi h hF
      intro a b ha hab hb hn
      apply segment a b ha hab hb
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr (hb.trans hvhi)
      · exact hn w hw
    have hlv := lt_of_not_ge hvlo
    have hvh := lt_of_not_ge hvhi
    by_cases hp : 0 < F lo - F v
    · obtain ⟨x, hx, hxv, hg⟩ := ih lo v hlv hp (by
        intro a b ha hab hb hn
        apply segment a b ha hab (hb.trans hvh.le)
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr hb
        · exact hn w hw)
      exact ⟨x, hx, hxv.trans hvh, hg⟩
    · obtain ⟨x, hvx, hx, hg⟩ := ih v hi hvh (by linarith) (by
        intro a b ha hab hb hn
        apply segment a b (hlv.le.trans ha) hab hb
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl ha
        · exact hn w hw)
      exact ⟨x, hlv.trans hvx, hx, hg⟩

private theorem prefix_le_hinge (l : List ℝ) (x : ℝ) (j : ℕ) (hj : j ≤ l.length) :
    (l.take j).sum ≤ (j : ℝ) * x + hinge l x := by
  induction l generalizing j with
  | nil =>
    have hz : j = 0 := by simpa using hj
    subst j
    simp [hinge]
  | cons a l ih =>
    cases j with
    | zero => simpa using hinge_nonneg (a :: l) x
    | succ j =>
      have ht := ih j (Nat.le_of_succ_le_succ hj)
      change a + (l.take j).sum ≤
        ((j + 1 : ℕ) : ℝ) * x + (max (a - x) 0 + hinge l x)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [le_max_left (a - x) (0 : ℝ)]

private theorem prefix_eq_hinge (s : List ℝ) (hs : s.Pairwise (· ≥ ·))
    (j : ℕ) (hj : j ≤ s.length) (u : ℝ) (hu : 0 ≤ u)
    (hb : ∀ a ∈ s, 0 ≤ a ∧ a ≤ u) :
    ∃ x ∈ Set.Icc (0 : ℝ) u, (s.take j).sum = (j : ℝ) * x + hinge s x := by
  induction s generalizing j u with
  | nil =>
    have hz : j = 0 := by simpa using hj
    subst j
    exact ⟨0, ⟨le_rfl, hu⟩, by simp [hinge]⟩
  | cons a l ih =>
    cases j with
    | zero =>
      refine ⟨u, ⟨hu, le_rfl⟩, ?_⟩
      simp [hinge_eq_zero (a :: l) u (fun b hb' => (hb b hb').2)]
    | succ j =>
      have ha := hb a (by simp)
      obtain ⟨x, hx, he⟩ := ih (List.pairwise_cons.mp hs).2 j
        (Nat.le_of_succ_le_succ hj) a ha.1
        (fun b hbl => ⟨(hb b (by simp [hbl])).1, (List.pairwise_cons.mp hs).1 b hbl⟩)
      refine ⟨x, ⟨hx.1, hx.2.trans ha.2⟩, ?_⟩
      change a + (l.take j).sum =
        ((j + 1 : ℕ) : ℝ) * x + (max (a - x) 0 + hinge l x)
      rw [he, Nat.cast_add, Nat.cast_one, max_eq_left (sub_nonneg.mpr hx.2)]
      ring

theorem finiteHinge : FiniteHinge := by
  classical
  intro b s hlen _ hs hb hs' hsum hcross j hj
  let nodes := (b ++ s).toFinset
  let F := fun x => hinge b x - hinge s x
  let G := fun x => (above b x : ℝ) - (above s x : ℝ)
  have hseg : ∀ lo hi : ℝ, lo < hi → (∀ v ∈ nodes, v ≤ lo ∨ hi ≤ v) →
      F lo - F hi = (hi - lo) * G ((lo + hi) / 2) := by
    intro lo hi h hnodes
    have hl : lo < (lo + hi) / 2 := by linarith
    have hh : (lo + hi) / 2 < hi := by linarith
    have hB := hinge_segment b hl hh (fun a ha => hnodes a (by simp [nodes, ha]))
    have hS := hinge_segment s hl hh (fun a ha => hnodes a (by simp [nodes, ha]))
    dsimp [F, G]
    linear_combination hB - hS
  have hzero : F 0 ≤ 0 := by
    dsimp [F]
    rw [hinge_at_zero b (fun a ha => (hb a ha).1), hinge_at_zero s (fun a ha => (hs' a ha).1)]
    exact sub_nonpos.mpr hsum
  have hone : F 1 = 0 := by
    dsimp [F]
    rw [hinge_eq_zero b 1 (fun a ha => (hb a ha).2),
      hinge_eq_zero s 1 (fun a ha => (hs' a ha).2), sub_zero]
  obtain ⟨x, hx, hprefix⟩ := prefix_eq_hinge s (List.sortedGE_iff_pairwise.mp hs) j hj 1
    zero_le_one hs'
  have hFx : F x ≤ 0 := by
    by_contra! hp
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
    obtain ⟨y, hxy, hy1, hGy⟩ := positive_segment F G nodes x 1 hx1 (by linarith)
      (fun a b _ hab _ hn => hseg a b hab hn)
    obtain ⟨t, ht0, htx, hGt⟩ := positive_segment (fun a => -F a) (fun a => -G a)
      nodes 0 x hx0 (by linarith)
      (fun a b _ hab _ hn => by linarith [hseg a b hab hn])
    have hfy : 0 < countGap b s y := by
      dsimp [G] at hGy
      unfold countGap
      exact_mod_cast hGy
    have hft := hcross t y ht0 (htx.trans hxy) hy1 hfy
    have hReal : 0 ≤ G t := by
      dsimp [G]
      unfold countGap at hft
      exact_mod_cast hft
    linarith
  rw [hprefix]
  have hle := prefix_le_hinge b x j (by rwa [hlen])
  dsimp [F] at hFx
  linarith

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
