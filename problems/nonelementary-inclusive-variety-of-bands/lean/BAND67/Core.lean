import BAND67.Band

/-! Section 3, steps 1 to 3: no letter can be deleted, so the five values are generators of five types. -/

namespace BAND67

theorem fix_four : ∀ s : Finset Ty, s.card = 4 → ∀ k : K, (∀ t ∈ s, kfix t k = true) → k = .e := by
  decide +kernel

theorem fix_three : ∀ s : Finset Ty, s.card = 3 → ∀ k : K, k ≠ .e → (∀ t ∈ s, kfix t k = true) →
    Ty.w1 ∈ s ∨ Ty.w2 ∈ s := by
  decide +kernel

theorem five : ∀ t1 t2 t3 t4 t5 : Ty, [t1, t2, t3, t4, t5].Nodup →
    ∀ s, s = t1 ∨ s = t2 ∨ s = t3 ∨ s = t4 ∨ s = t5 := by
  decide +kernel

theorem card_ty_le (s : Finset Ty) : s.card ≤ 5 := s.card_le_univ

theorem univ_of_card {s : Finset Ty} (h : 5 ≤ s.card) : s = Finset.univ :=
  Finset.eq_univ_of_card s (le_antisymm (card_ty_le s) h)

theorem strict {a m : Amb} (ha : Pr a) (hm : Pr m) (h : a * m ≠ m) : m.c.card < (a * m).c.card := by
  apply Finset.card_lt_card
  refine ⟨by simp, fun h' => h (absorb ha hm ?_)⟩
  exact (Finset.union_subset_iff.1 h').1

/-- A generator of type `w1` or `w2` fixes a point or sends it to `e`. -/
theorem act_w (G : Gen) (h : G.ty = .w1 ∨ G.ty = .w2) (s : D) : act G s = s ∨ act G s = .e := by
  cases G <;> simp [Gen.ty] at h <;> cases s <;> simp [act]

theorem w_or {x : Amb} (hx : Pr x) {w : Ty} (hw : w = .w1 ∨ w = .w2) (c' : Finset Ty) (s : D)
    (hs : ∀ t ∈ c', Fix t s) : x.c ⊆ insert w c' → x.f s = s ∨ x.f s = .e := by
  have key : ∀ G : Gen, G.ty ∈ insert w c' → act G s = s ∨ act G s = .e := by
    intro G hG
    rcases Finset.mem_insert.1 hG with h | h
    · exact act_w G (h ▸ hw) s
    · exact Or.inl (act_fix G s (hs _ h))
  refine Pr.ind (p := fun x => x.c ⊆ insert w c' → x.f s = s ∨ x.f s = .e) ?_ ?_ hx
  · intro G h
    exact key G (h (by simp))
  · intro G x _ ih h
    have h2 : x.c ⊆ insert w c' := fun t ht => h (by simp [ht])
    rw [mul_f]
    rcases ih h2 with h3 | h3 <;> rw [h3]
    · exact key G (h (by simp))
    · exact Or.inr (act_e G)

/-- Step 2: the last value is not a point. -/
theorem step2 {a1 a2 a3 a4 E : Amb} {d : D} (h1 : Pr a1) (h2 : Pr a2) (h3 : Pr a3) (h4 : Pr a4)
    (hE : a1 * (a2 * (a3 * (a4 * pt d))) = E)
    (o1 : a2 * (a3 * (a4 * pt d)) ≠ E) (o2 : a1 * (a3 * (a4 * pt d)) ≠ E)
    (o3 : a1 * (a2 * (a4 * pt d)) ≠ E) (o4 : a1 * (a2 * (a3 * pt d)) ≠ E)
    (o5 : a1 * (a2 * (a3 * a4)) ≠ E) : False := by
  have h34 := h3.mul h4
  have h234 := h2.mul h34
  have h1234 := h1.mul h234
  have n4 := h4.ne.card_pos
  have n3 := strict h3 h4 fun h => o3 (by rw [← hE, ← mul_assoc a3, h])
  have n2 := strict h2 h34 fun h => o2 (by
    rw [← hE, ← mul_assoc a3, ← mul_assoc a2, h])
  have n1 := strict h1 h234 fun h => o1 (by
    rw [← hE, ← mul_assoc a3, ← mul_assoc a2, ← mul_assoc a1, h])
  have hE' : E = pt ((a1 * (a2 * (a3 * a4))).f d) := by rw [← hE]; simp
  have n0 : (a1 * (a2 * (a3 * a4))).c.card ≠ 5 := by
    intro h
    have h' := h1234.full (univ_of_card h.ge)
    apply o5
    rw [hE', h']; rfl
  have n0' := card_ty_le (a1 * (a2 * (a3 * a4))).c
  have hEe : (a1 * (a2 * (a3 * a4))).f d = .e :=
    kind_e.1 (fix_four _ (by omega) _ fun t ht => h1234.mem t ht d)
  have s2 : a2.f (a3.f (a4.f d)) ≠ .e := by
    intro h
    apply o1
    rw [hE', hEe]; simp [h]
  have s3 : a3.f (a4.f d) ≠ .e := fun h => s2 (by rw [h, h2.e])
  have s4 : a4.f d ≠ .e := fun h => s3 (by rw [h, h3.e])
  have hw := fix_three (a2 * (a3 * a4)).c (by omega) (a2.f (a3.f (a4.f d))).kind
    (fun h => s2 (kind_e.1 h)) fun t ht => h234.mem t ht d
  obtain ⟨w, hw, hwm⟩ : ∃ w, (w = Ty.w1 ∨ w = Ty.w2) ∧ w ∈ (a2 * (a3 * a4)).c := by
    rcases hw with h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  have grow : ∀ {s s' : Finset Ty}, w ∉ s → w ∈ s' → s ⊆ s' → s'.card = s.card + 1 →
      s' = insert w s := by
    intro s s' a b c e
    exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset b c)
      (by rw [Finset.card_insert_of_notMem a, e])).symm
  by_cases w4 : w ∈ a4.c
  · have := grow (s := ∅) (by simp) w4 (by simp) (by simp; omega)
    rcases w_or h4 hw ∅ d (by simp) this.le with h | h
    · exact o4 (by rw [← hE, mul_pt a4, h])
    · exact s4 h
  by_cases w3 : w ∈ (a3 * a4).c
  · have := grow w4 w3 (by simp) (by omega)
    rcases w_or h3 hw a4.c (a4.f d) (fun t ht => h4.mem t ht d)
      (fun t ht => this ▸ (by simp [ht] : t ∈ (a3 * a4).c)) with h | h
    · exact o3 (by rw [← hE, mul_pt a4, mul_pt a3, h])
    · exact s3 h
  · have := grow w3 hwm (by simp) (by omega)
    rcases w_or h2 hw (a3 * a4).c (a3.f (a4.f d)) (fun t ht => h34.mem t ht d)
      (fun t ht => this ▸ (by simp [ht] : t ∈ (a2 * (a3 * a4)).c)) with h | h
    · exact o2 (by rw [← hE, mul_pt a4, mul_pt a3, mul_pt a2, h])
    · exact s2 h

/-- Steps 1 to 3. -/
theorem core {a1 a2 a3 a4 a5 E : Amb} (h1 : a1 ∈ T) (h2 : a2 ∈ T) (h3 : a3 ∈ T) (h4 : a4 ∈ T)
    (h5 : a5 ∈ T) (hE : a1 * (a2 * (a3 * (a4 * a5))) = E)
    (p1 : a1 ≠ E) (p2 : a1 * a2 ≠ E) (p3 : a1 * (a2 * a3) ≠ E)
    (o1 : a2 * (a3 * (a4 * a5)) ≠ E) (o2 : a1 * (a3 * (a4 * a5)) ≠ E)
    (o3 : a1 * (a2 * (a4 * a5)) ≠ E) (o4 : a1 * (a2 * (a3 * a5)) ≠ E)
    (o5 : a1 * (a2 * (a3 * a4)) ≠ E) :
    E = pt .e ∧ ∃ G1 G2 G3 G4 G5 : Gen, a1 = gn G1 ∧ a2 = gn G2 ∧ a3 = gn G3 ∧ a4 = gn G4 ∧
      a5 = gn G5 ∧ [G1.ty, G2.ty, G3.ty, G4.ty, G5.ty].Nodup := by
  rcases h1 with ⟨d, rfl⟩ | h1
  · exact (p1 (by rw [← hE]; simp)).elim
  rcases h2 with ⟨d, rfl⟩ | h2
  · exact (p2 (by rw [← hE]; simp)).elim
  rcases h3 with ⟨d, rfl⟩ | h3
  · exact (p3 (by rw [← hE]; simp)).elim
  rcases h4 with ⟨d, rfl⟩ | h4
  · exact (o5 (by rw [← hE]; simp)).elim
  rcases h5 with ⟨d, rfl⟩ | h5
  · exact (step2 h1 h2 h3 h4 hE o1 o2 o3 o4 o5).elim
  change Pr _ at h1 h2 h3 h4 h5
  have h45 := h4.mul h5
  have h345 := h3.mul h45
  have h2345 := h2.mul h345
  have hall := h1.mul h2345
  have n5 := h5.ne.card_pos
  have n4 := strict h4 h5 fun h => o4 (by rw [← hE, h])
  have n3 := strict h3 h45 fun h => o3 (by rw [← hE, h])
  have n2 := strict h2 h345 fun h => o2 (by rw [← hE, h])
  have n1 := strict h1 h2345 fun h => o1 (by rw [← hE, h])
  have hu := univ_of_card (s := (a1 * (a2 * (a3 * (a4 * a5)))).c) (by omega)
  have hEe : E = pt .e := hE ▸ hall.full hu
  have priv : ∀ {x : Amb}, Pr x → x ≠ E → ∃ t, t ∉ x.c := by
    intro x hx hne
    by_contra h
    push Not at h
    exact hne (hEe ▸ hx.full (Finset.eq_univ_iff_forall.2 h))
  obtain ⟨t1, q1⟩ := priv h2345 o1
  obtain ⟨t2, q2⟩ := priv (h1.mul h345) o2
  obtain ⟨t3, q3⟩ := priv (h1.mul (h2.mul h45)) o3
  obtain ⟨t4, q4⟩ := priv (h1.mul (h2.mul (h3.mul h5))) o4
  obtain ⟨t5, q5⟩ := priv (h1.mul (h2.mul (h3.mul h4))) o5
  have hu' : ∀ t, t ∈ (a1 * (a2 * (a3 * (a4 * a5)))).c := fun t => hu ▸ Finset.mem_univ t
  simp only [mul_c, Finset.mem_union, not_or] at q1 q2 q3 q4 q5 hu'
  have m1 : t1 ∈ a1.c := by
    rcases hu' t1 with h | h | h | h | h
    exacts [h, (q1.1 h).elim, (q1.2.1 h).elim, (q1.2.2.1 h).elim, (q1.2.2.2 h).elim]
  have m2 : t2 ∈ a2.c := by
    rcases hu' t2 with h | h | h | h | h
    exacts [(q2.1 h).elim, h, (q2.2.1 h).elim, (q2.2.2.1 h).elim, (q2.2.2.2 h).elim]
  have m3 : t3 ∈ a3.c := by
    rcases hu' t3 with h | h | h | h | h
    exacts [(q3.1 h).elim, (q3.2.1 h).elim, h, (q3.2.2.1 h).elim, (q3.2.2.2 h).elim]
  have m4 : t4 ∈ a4.c := by
    rcases hu' t4 with h | h | h | h | h
    exacts [(q4.1 h).elim, (q4.2.1 h).elim, (q4.2.2.1 h).elim, h, (q4.2.2.2 h).elim]
  have m5 : t5 ∈ a5.c := by
    rcases hu' t5 with h | h | h | h | h
    exacts [(q5.1 h).elim, (q5.2.1 h).elim, (q5.2.2.1 h).elim, (q5.2.2.2 h).elim, h]
  have nd : [t1, t2, t3, t4, t5].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨fun h => q2.1 (h ▸ m1), fun h => q3.1 (h ▸ m1), fun h => q4.1 (h ▸ m1), fun h => q5.1 (h ▸ m1)⟩,
      ⟨fun h => q3.2.1 (h ▸ m2), fun h => q4.2.1 (h ▸ m2), fun h => q5.2.1 (h ▸ m2)⟩,
      ⟨fun h => q4.2.2.1 (h ▸ m3), fun h => q5.2.2.1 (h ▸ m3)⟩,
      fun h => q5.2.2.2 (h ▸ m4)⟩
  have all := five _ _ _ _ _ nd
  have c1 : a1.c = {t1} := by
    ext s; rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ m1⟩
    rcases all s with rfl | rfl | rfl | rfl | rfl
    exacts [rfl, (q2.1 h).elim, (q3.1 h).elim, (q4.1 h).elim, (q5.1 h).elim]
  have c2 : a2.c = {t2} := by
    ext s; rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ m2⟩
    rcases all s with rfl | rfl | rfl | rfl | rfl
    exacts [(q1.1 h).elim, rfl, (q3.2.1 h).elim, (q4.2.1 h).elim, (q5.2.1 h).elim]
  have c3 : a3.c = {t3} := by
    ext s; rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ m3⟩
    rcases all s with rfl | rfl | rfl | rfl | rfl
    exacts [(q1.2.1 h).elim, (q2.2.1 h).elim, rfl, (q4.2.2.1 h).elim, (q5.2.2.1 h).elim]
  have c4 : a4.c = {t4} := by
    ext s; rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ m4⟩
    rcases all s with rfl | rfl | rfl | rfl | rfl
    exacts [(q1.2.2.1 h).elim, (q2.2.2.1 h).elim, (q3.2.2.1 h).elim, rfl, (q5.2.2.2 h).elim]
  have c5 : a5.c = {t5} := by
    ext s; rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ m5⟩
    rcases all s with rfl | rfl | rfl | rfl | rfl
    exacts [(q1.2.2.2 h).elim, (q2.2.2.2 h).elim, (q3.2.2.2 h).elim, (q4.2.2.2 h).elim, rfl]
  obtain ⟨G1, rfl, e1⟩ := h1.single _ c1
  obtain ⟨G2, rfl, e2⟩ := h2.single _ c2
  obtain ⟨G3, rfl, e3⟩ := h3.single _ c3
  obtain ⟨G4, rfl, e4⟩ := h4.single _ c4
  obtain ⟨G5, rfl, e5⟩ := h5.single _ c5
  exact ⟨hEe, G1, G2, G3, G4, G5, e1, e2, e3, e4, e5, nd⟩

end BAND67
