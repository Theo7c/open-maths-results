import GAM.Geo2

/-! # Step 4 pieces: no six-point `K₄` configuration after a contraction; two long lines plus a line. -/

namespace GAM
open Submodule Module

variable {V Q Q' : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Q'] [Module ℝ Q']
variable [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Q']

theorem three_on {q : V → Q} {S : Finset V} {L : Submodule ℝ Q} {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h1 : q a ∈ L) (h2 : q b ∈ L) (h3 : q c ∈ L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    1 ≤ (on q S L).card - 2 := by
  have : 2 < (on q S L).card := Finset.two_lt_card.2
    ⟨a, mem_on.2 ⟨ha, h1⟩, b, mem_on.2 ⟨hb, h2⟩, c, mem_on.2 ⟨hc, h3⟩, hab, hac, hbc⟩
  omega

/-- Six points and four three-point lines (the cycle matroid of `K₄`) violate the inequality. -/
theorem no_k4 {q : V → Q} (hq : Ineq q) {v c₁ c₂ x₁ x₂ b : V}
    (hS : ∀ S : Finset V, (∀ y ∈ S, y = v ∨ y = c₁ ∨ y = c₂ ∨ y = x₁ ∨ y = x₂ ∨ y = b) → Simple q S)
    (h1 : v ≠ c₁) (h2 : v ≠ c₂) (h3 : c₁ ≠ c₂) (h4 : v ≠ x₁) (h5 : v ≠ x₂)
    (hbn : b ≠ c₁ ∧ b ≠ c₂ ∧ b ≠ x₁ ∧ b ≠ x₂) {L₁ L₂ : Submodule ℝ Q} (hL₁ : finrank ℝ L₁ = 2)
    (hL₂ : finrank ℝ L₂ = 2) (m1 : q v ∈ L₁) (m2 : q c₁ ∈ L₁) (m3 : q c₂ ∈ L₁) (m4 : q v ∈ L₂) (m5 : q x₁ ∈ L₂)
    (m6 : q x₂ ∈ L₂) (n1 : q x₁ ∉ L₁) (n2 : q x₂ ∉ L₁) (n3 : q c₁ ∉ L₂) (n4 : q c₂ ∉ L₂)
    (hb1 : q b ∈ span ℝ {q c₁, q x₁}) (hb2 : q b ∈ span ℝ {q c₂, q x₂}) : False := by
  classical
  let S : Finset V := {v, c₁, c₂, x₁, x₂, b}
  have hSS : Simple q S := hS S fun y hy => by simpa [S] using hy
  have iv : v ∈ S := by simp [S]
  have ic₁ : c₁ ∈ S := by simp [S]
  have ic₂ : c₂ ∈ S := by simp [S]
  have ix₁ : x₁ ∈ S := by simp [S]
  have ix₂ : x₂ ∈ S := by simp [S]
  have ib : b ∈ S := by simp [S]
  have e1 : c₁ ≠ x₁ := fun h => n1 (h ▸ m2)
  have e2 : c₂ ≠ x₂ := fun h => n2 (h ▸ m3)
  let L₃ := span ℝ {q c₁, q x₁}
  let L₄ := span ℝ {q c₂, q x₂}
  have hL₃ : finrank ℝ L₃ = 2 := fr_pair' hSS ic₁ ix₁ e1
  have hL₄ : finrank ℝ L₄ = 2 := fr_pair' hSS ic₂ ix₂ e2
  have p1 : q c₁ ∈ L₃ := subset_span (by simp)
  have p2 : q x₁ ∈ L₃ := subset_span (by simp)
  have p3 : q c₂ ∈ L₄ := subset_span (by simp)
  have p4 : q x₂ ∈ L₄ := subset_span (by simp)
  have d12 : L₁ ≠ L₂ := fun h => n1 (h ▸ m5)
  have d13 : L₁ ≠ L₃ := fun h => n1 (h ▸ p2)
  have d14 : L₁ ≠ L₄ := fun h => n2 (h ▸ p4)
  have d23 : L₂ ≠ L₃ := fun h => n3 (h ▸ p1)
  have d24 : L₂ ≠ L₄ := fun h => n4 (h ▸ p3)
  have d34 : L₃ ≠ L₄ := fun h => d13 (by
    rw [← line_eq hSS ic₁ ic₂ h3 hL₁ m2 m3, line_eq hSS ic₁ ic₂ h3 hL₃ p1 (h ▸ p3)])
  have hxx : x₁ ≠ x₂ := fun h => d34 (by
    rw [← line_eq hSS ib ix₁ hbn.2.2.1 hL₃ hb1 p2, line_eq hSS ib ix₁ hbn.2.2.1 hL₄ hb2 (h ▸ p4)])
  have hI := hq S hSS {L₁, L₂, L₃, L₄} (by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl <;> assumption)
  rw [Finset.sum_insert (by simp [d12, d13, d14]), Finset.sum_insert (by simp [d23, d24]),
    Finset.sum_insert (by simp [d34]), Finset.sum_singleton] at hI
  have i1 := three_on iv ic₁ ic₂ m1 m2 m3 h1 h2 h3
  have i2 := three_on iv ix₁ ix₂ m4 m5 m6 h4 h5 hxx
  have i3 := three_on ic₁ ix₁ ib p1 p2 hb1 e1 hbn.1.symm hbn.2.2.1.symm
  have i4 := three_on ic₂ ix₂ ib p3 p4 hb2 e2 hbn.2.1.symm hbn.2.2.2.symm
  have i5 : 3 ≤ finrank ℝ (span ℝ (q '' (S : Set V))) := by
    have hn : q x₁ ∉ span ℝ {q v, q c₁} := by rwa [line_eq hSS iv ic₁ h1 hL₁ m1 m2]
    have := fr_insert hn
    rw [fr_pair' hSS iv ic₁ h1] at this
    refine le_of_eq_of_le this.symm (finrank_mono (span_mono ?_))
    rintro _ (rfl | rfl | rfl)
    exacts [⟨_, ix₁, rfl⟩, ⟨_, iv, rfl⟩, ⟨_, ic₁, rfl⟩]
  have i6 : S.card ≤ 6 := Finset.card_le_six
  omega

set_option maxHeartbeats 1000000 in
/-- Two skew-to-`Π` long lines and an ordinary line `ab` of the plane `Π` with `a` outside `F₁ ∪ F₂`'s plane. -/
theorem two_heavy_ordinary {q : V → Q} {S : Finset V} (hS : Simple q S) {v a b : V} (hv : v ∈ S)
    {F₁ F₂ P : Submodule ℝ Q} (hF₁ : finrank ℝ F₁ = 2) (hF₂ : finrank ℝ F₂ = 2) (hne : F₁ ≠ F₂)
    (hvF₁ : q v ∈ F₁) (hvF₂ : q v ∈ F₂) (hF₁3 : 3 ≤ (on q S F₁).card)
    (hi₁ : F₁ ⊓ P = span ℝ {q v}) (hi₂ : F₂ ⊓ P = span ℝ {q v})
    (hcov : ∀ x ∈ S, q x ∈ F₁ ∨ q x ∈ F₂ ∨ q x ∈ P)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (haP : q a ∈ P) (hbP : q b ∈ P)
    (hord : ∀ x ∈ S, q x ∈ P → q x ∈ span ℝ {q a, q b} → x = a ∨ x = b)
    (hav : a ≠ v) (hbv : b ≠ v) (haF : q a ∉ F₁ ⊔ F₂)
    {f : Q →ₗ[ℝ] Q'} (hf : LinearMap.ker f = span ℝ {q a}) (hfq : Ineq (f ∘ q)) : ThreePt q S := by
  classical
  by_contra hno
  have hvP : q v ∈ P := by
    have : q v ∈ F₁ ⊓ P := by rw [hi₁]; exact mem_span_singleton_self _
    exact this.2
  have hvab : q v ∉ span ℝ {q a, q b} := fun h => (hord v hv hvP h).elim (fun e => hav e.symm) fun e => hbv e.symm
  have hinf : F₁ ⊓ F₂ = span ℝ {q v} := inf_line hF₁ hF₂ hne (hS.1 v hv) hvF₁ hvF₂
  have onP : ∀ {F : Submodule ℝ Q}, F ⊓ P = span ℝ {q v} → ∀ y ∈ S, q y ∈ F → y ≠ v → q y ∉ P := by
    intro F hF y hy hyF hyv hyP
    have : q y ∈ F ⊓ P := ⟨hyF, hyP⟩
    rw [hF] at this
    exact hyv (hS.2 y hy v hv this)
  have hstep : ∀ c ∈ S, q c ∈ F₁ → c ≠ v → ∃ x ∈ S, q x ∈ F₂ ∧ x ≠ v ∧ q x ∈ span ℝ {q c, q a, q b} := by
    intro c hc hcF hcv
    have hcP := onP hi₁ c hc hcF hcv
    by_contra hh
    push Not at hh
    refine hno ⟨a, ha, b, hb, c, hc, hab, fun h => hcP ?_, fun x hx hxl => ?_⟩
    · exact (span_le.2 (by rintro _ (rfl | rfl) <;> assumption) : span ℝ {q a, q b} ≤ P) h
    · obtain ⟨h1, h2⟩ := cone hS hi₁ hc hcF hcP haP hbP hvab hx hxl
      have hP : q x ∈ P → x = a ∨ x = b ∨ x = c := fun h =>
        (hord x hx h (h1 h)).elim Or.inl fun e => Or.inr (Or.inl e)
      rcases hcov x hx with h | h | h
      · exact Or.inr (Or.inr (h2 h))
      · by_cases hxv : x = v
        · exact hP (hxv ▸ hvP)
        · exact (hh x hx h hxv hxl).elim
      · exact hP h
  obtain ⟨c₁, hc₁, c₂, hc₂, h1, h2, h3, h4, h5⟩ := exists_other hF₁3 v
  obtain ⟨x₁, hx₁, h6, h7, h8⟩ := hstep c₁ hc₁ h1 h3
  obtain ⟨x₂, hx₂, h9, h10, h11⟩ := hstep c₂ hc₂ h2 h4
  -- the elements of `F₁ ∪ F₂` stay different after projecting from `a`
  have drop : ∀ {G : Submodule ℝ Q} {y : Q}, G ≤ F₁ ⊔ F₂ → y ∈ F₁ ⊔ F₂ → f y ∈ G.map f → y ∈ G := by
    intro G y hG hy hyG
    obtain ⟨z, hz, hzy⟩ := hyG
    have : y - z ∈ span ℝ {q a} := by rw [← hf, LinearMap.mem_ker, map_sub, hzy, sub_self]
    obtain ⟨t, ht⟩ := mem_span_singleton.1 this
    have hy' : y = t • q a + z := by rw [ht]; abel
    have ht0 : t = 0 := mem_of_smul_add haF (hG hz) (hy' ▸ hy)
    rw [hy', ht0, zero_smul, zero_add]
    exact hz
  have l1 : F₁ ≤ F₁ ⊔ F₂ := le_sup_left
  have l2 : F₂ ≤ F₁ ⊔ F₂ := le_sup_right
  have key : ∀ y ∈ S, y ≠ v → q y ∈ F₁ → q y ∉ F₂ := by
    intro y hy hyv h h'
    have : q y ∈ F₁ ⊓ F₂ := ⟨h, h'⟩
    rw [hinf] at this
    exact hyv (hS.2 y hy v hv this)
  have hlin : ∀ y, (y = v ∨ y = c₁ ∨ y = c₂ ∨ y = x₁ ∨ y = x₂) → y ∈ S ∧ q y ∈ F₁ ⊔ F₂ ∧ (q y ∈ P → y = v) := by
    rintro y (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hv, l1 hvF₁, fun _ => rfl⟩
    · exact ⟨hc₁, l1 h1, fun h => (onP hi₁ _ hc₁ h1 h3 h).elim⟩
    · exact ⟨hc₂, l1 h2, fun h => (onP hi₁ _ hc₂ h2 h4 h).elim⟩
    · exact ⟨hx₁, l2 h6, fun h => (onP hi₂ _ hx₁ h6 h7 h).elim⟩
    · exact ⟨hx₂, l2 h9, fun h => (onP hi₂ _ hx₂ h9 h10 h).elim⟩
  have hnab : ∀ y, (y = v ∨ y = c₁ ∨ y = c₂ ∨ y = x₁ ∨ y = x₂) → q y ∉ span ℝ {q a, q b} := by
    intro y hy h
    obtain ⟨-, -, h3⟩ := hlin y hy
    have : q y ∈ P := (span_le.2 (by rintro _ (rfl | rfl) <;> assumption) : span ℝ {q a, q b} ≤ P) h
    rw [h3 this] at h
    exact hvab h
  have hba : q b ∉ span ℝ {q a} := fun h => hab (hS.2 b hb a ha h).symm
  have hsimple : ∀ y, (y = v ∨ y = c₁ ∨ y = c₂ ∨ y = x₁ ∨ y = x₂ ∨ y = b) →
      ∀ z, (z = v ∨ z = c₁ ∨ z = c₂ ∨ z = x₁ ∨ z = x₂ ∨ z = b) →
      f (q y) ≠ 0 ∧ (f (q y) ∈ span ℝ {f (q z)} → y = z) := by
    intro y hy z hz
    replace hy : (y = v ∨ y = c₁ ∨ y = c₂ ∨ y = x₁ ∨ y = x₂) ∨ y = b := by simpa only [or_assoc] using hy
    replace hz : (z = v ∨ z = c₁ ∨ z = c₂ ∨ z = x₁ ∨ z = x₂) ∨ z = b := by simpa only [or_assoc] using hz
    have hya : q y ∉ span ℝ {q a} := by
      rcases hy with hy | rfl
      · exact fun h => hnab y hy (span_mono (by simp) h)
      · exact hba
    refine ⟨fun h => hya (by rw [← hf]; exact h), fun h => ?_⟩
    rcases hz with hz | rfl
    · rcases hy with hy | rfl
      · refine hS.2 y (hlin y hy).1 z (hlin z hz).1 (drop ?_ (hlin y hy).2.1 ?_)
        · exact (span_singleton_le_iff_mem _ _).2 (hlin z hz).2.1
        · rwa [map_span, Set.image_singleton]
      · exfalso
        have h' : q y ∈ span ℝ (insert (q a) {q z}) := mem_of_map hf (by simpa using h)
        obtain ⟨t, w, hw, hyw⟩ := mem_span_insert.1 h'
        obtain ⟨s, rfl⟩ := mem_span_singleton.1 hw
        have hs : s ≠ 0 := by
          rintro rfl
          exact hba (mem_span_singleton.2 ⟨t, by rw [hyw]; simp⟩)
        refine hnab z hz ((smul_mem_iff _ hs).1 ?_)
        have : s • q z = q y - t • q a := by rw [hyw]; abel
        rw [this]
        exact sub_mem (subset_span (by simp)) (smul_mem _ _ (subset_span (by simp)))
    · rcases hy with hy | rfl
      · exact (hnab y hy (mem_of_map hf (by simpa using h))).elim
      · rfl
  have hfin : ∀ {F : Submodule ℝ Q}, F ≤ F₁ ⊔ F₂ → finrank ℝ F = 2 → finrank ℝ (F.map f) = 2 := by
    intro F hF h
    rw [← h]
    have hd : Disjoint F (LinearMap.ker f) := by
      rw [hf, disjoint_def]
      intro y hy hya
      obtain ⟨t, rfl⟩ := mem_span_singleton.1 hya
      have := mem_of_smul_add (t := t) (y := 0) haF (zero_mem _) (by simpa using hF hy)
      simp [this]
    have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict F)
    have h2 : LinearMap.ker (f.domRestrict F) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro y hy
      exact Subtype.ext (disjoint_def.1 hd y y.2 hy)
    rw [h2, finrank_bot, LinearMap.range_domRestrict, add_zero] at h1
    exact h1
  have hup : ∀ x, (x = v ∨ x = c₁ ∨ x = c₂ ∨ x = x₁ ∨ x = x₂) →
      (x = v ∨ x = c₁ ∨ x = c₂ ∨ x = x₁ ∨ x = x₂ ∨ x = b) := by
    rintro x (h | h | h | h | h) <;> simp [h]
  have hbx : ∀ c x, (x = v ∨ x = c₁ ∨ x = c₂ ∨ x = x₁ ∨ x = x₂) →
      (c = v ∨ c = c₁ ∨ c = c₂ ∨ c = x₁ ∨ c = x₂) → x ≠ c → q x ∈ span ℝ {q c, q a, q b} →
      f (q b) ∈ span ℝ {f (q c), f (q x)} := by
    intro c x hx hc hxc hxl
    obtain ⟨t, y, hy, h12⟩ := mem_span_insert.1 hxl
    obtain ⟨r, s, rfl⟩ := mem_span_pair.1 hy
    have hfa : f (q a) = 0 := by rw [← LinearMap.mem_ker, hf]; exact mem_span_singleton_self _
    have h13 : f (q x) = t • f (q c) + s • f (q b) := by rw [h12]; simp [hfa]
    have hs : s ≠ 0 := by
      rintro rfl
      exact hxc ((hsimple x (hup x hx) c (hup c hc)).2 (mem_span_singleton.2 ⟨t, by rw [h13]; simp⟩))
    refine (smul_mem_iff _ hs).1 ?_
    have : s • f (q b) = f (q x) - t • f (q c) := by rw [h13]; abel
    rw [this]
    exact sub_mem (subset_span (by simp)) (smul_mem _ _ (subset_span (by simp)))
  have hbne : ∀ y, (y = v ∨ y = c₁ ∨ y = c₂ ∨ y = x₁ ∨ y = x₂) → b ≠ y := by
    rintro y hy rfl
    exact hnab b hy (subset_span (by simp))
  have hxF : ∀ x ∈ S, q x ∈ F₂ → x ≠ v → q x ∉ F₁ := fun x hx h h' h'' => key x hx h' h'' h
  refine no_k4 hfq (v := v) (c₁ := c₁) (c₂ := c₂) (x₁ := x₁) (x₂ := x₂) (b := b) (L₁ := F₁.map f) (L₂ := F₂.map f)
    ?_ h3.symm h4.symm h5 h7.symm h10.symm
    ⟨hbne _ (by simp), hbne _ (by simp), hbne _ (by simp), hbne _ (by simp)⟩ (hfin l1 hF₁) (hfin l2 hF₂)
    (mem_map_of_mem hvF₁) (mem_map_of_mem h1) (mem_map_of_mem h2) (mem_map_of_mem hvF₂) (mem_map_of_mem h6)
    (mem_map_of_mem h9) (fun h => hxF x₁ hx₁ h6 h7 (drop l1 (l2 h6) h)) (fun h => hxF x₂ hx₂ h9 h10 (drop l1 (l2 h9) h))
    (fun h => key c₁ hc₁ h3 h1 (drop l2 (l1 h1) h)) (fun h => key c₂ hc₂ h4 h2 (drop l2 (l1 h2) h))
    (hbx c₁ x₁ (by simp) (by simp) (fun h => hxF x₁ hx₁ h6 h7 (h ▸ h1)) h8)
    (hbx c₂ x₂ (by simp) (by simp) (fun h => hxF x₂ hx₂ h9 h10 (h ▸ h2)) h11)
  intro S' hS'
  refine ⟨fun y hy => (hsimple y (hS' y hy) y (hS' y hy)).1, fun y hy z hz h => ?_⟩
  exact (hsimple y (hS' y hy) z (hS' z hz)).2 h

/-- Case 4.1: the light elements outside the plane of the two long lines are collinear. -/
theorem two_heavy_collinear {q : V → Q} {S : Finset V} (hS : Simple q S) {v t : V} (hv : v ∈ S)
    {F₁ F₂ K : Submodule ℝ Q} (hF₁ : finrank ℝ F₁ = 2) (hF₂ : finrank ℝ F₂ = 2) (hne : F₁ ≠ F₂)
    (hvF₁ : q v ∈ F₁) (hvF₂ : q v ∈ F₂) (hF₁3 : 3 ≤ (on q S F₁).card) (hF₂3 : 3 ≤ (on q S F₂).card)
    (hK : finrank ℝ K ≤ 2) (ht : t ∈ S) (htK : q t ∈ K) (htF : q t ∉ F₁ ⊔ F₂)
    (hcov : ∀ x ∈ S, q x ∈ F₁ ∨ q x ∈ F₂ ∨ q x ∈ K) : ThreePt q S := by
  classical
  by_contra hno
  have hinf : F₁ ⊓ F₂ = span ℝ {q v} := inf_line hF₁ hF₂ hne (hS.1 v hv) hvF₁ hvF₂
  have key : ∀ y ∈ S, y ≠ v → q y ∈ F₁ → q y ∉ F₂ := by
    intro y hy hyv h h'
    have : q y ∈ F₁ ⊓ F₂ := ⟨h, h'⟩
    rw [hinf] at this
    exact hyv (hS.2 y hy v hv this)
  have l1 : F₁ ≤ F₁ ⊔ F₂ := le_sup_left
  have l2 : F₂ ≤ F₁ ⊔ F₂ := le_sup_right
  have hstep : ∀ a ∈ S, q a ∈ F₁ → a ≠ v → ∀ b ∈ S, q b ∈ F₂ → b ≠ v →
      K ≤ span ℝ {q t, q a, q b} ∧ ∃ x ∈ S, x ≠ t ∧ q x ∈ K := by
    intro a ha haF hav b hb hbF hbv
    have haF₂ := key a ha hav haF
    have hbF₁ : q b ∉ F₁ := fun h => key b hb hbv h hbF
    have hab : a ≠ b := fun h => hbF₁ (h ▸ haF)
    have hle : span ℝ {q a, q b} ≤ F₁ ⊔ F₂ := span_le.2 (by rintro _ (rfl | rfl); exacts [l1 haF, l2 hbF])
    have hx : ∃ x ∈ S, q x ∈ span ℝ {q t, q a, q b} ∧ x ≠ a ∧ x ≠ b ∧ x ≠ t := by
      by_contra hh
      push Not at hh
      refine hno ⟨a, ha, b, hb, t, ht, hab, fun h => htF (hle h), fun x hx hxl => ?_⟩
      by_contra h3
      push Not at h3
      exact h3.2.2 (hh x hx hxl h3.1 h3.2.1)
    obtain ⟨x, hx, hxl, hxa, hxb, hxt⟩ := hx
    have hxab : q x ∈ F₁ ⊔ F₂ → q x ∈ span ℝ {q a, q b} := by
      intro h
      obtain ⟨r, y, hy, hxy⟩ := mem_span_insert.1 hxl
      rw [hxy] at h
      rw [hxy, mem_of_smul_add htF (hle hy) h, zero_smul, zero_add]
      exact hy
    have hxK : q x ∈ K := by
      rcases hcov x hx with h | h | h
      · obtain ⟨r, s, hrs⟩ := mem_span_pair.1 (hxab (l1 h))
        have hs : s = 0 := mem_of_smul_add hbF₁ (smul_mem _ r haF) (by rw [add_comm, hrs]; exact h)
        refine (hxa (hS.2 x hx a ha (mem_span_singleton.2 ⟨r, ?_⟩))).elim
        rw [← hrs, hs, zero_smul, add_zero]
      · obtain ⟨r, s, hrs⟩ := mem_span_pair.1 (hxab (l2 h))
        have hs : r = 0 := mem_of_smul_add haF₂ (smul_mem _ s hbF) (by rw [hrs]; exact h)
        refine (hxb (hS.2 x hx b hb (mem_span_singleton.2 ⟨s, ?_⟩))).elim
        rw [← hrs, hs, zero_smul, zero_add]
      · exact h
    refine ⟨?_, x, hx, hxt, hxK⟩
    have h1 : span ℝ {q x, q t} = K := by
      refine eq_of_le_of_finrank_le (span_le.2 (by rintro _ (rfl | rfl) <;> assumption)) ?_
      rw [fr_pair' hS hx ht hxt]
      exact hK
    rw [← h1]
    exact span_le.2 (by
      rintro _ (rfl | rfl)
      exacts [hxl, subset_span (by simp)])
  obtain ⟨a₁, ha₁, a₂, ha₂, h1, h2, h3, h4, h5⟩ := exists_other hF₁3 v
  obtain ⟨b₁, hb₁, b₂, hb₂, g1, g2, g3, g4, g5⟩ := exists_other hF₂3 v
  obtain ⟨k1, x, hx, hxt, hxK⟩ := hstep a₁ ha₁ h1 h3 b₁ hb₁ g1 g3
  obtain ⟨k2, -⟩ := hstep a₂ ha₂ h2 h4 b₁ hb₁ g1 g3
  obtain ⟨k3, -⟩ := hstep a₁ ha₁ h1 h3 b₂ hb₂ g2 g4
  have hle : ∀ {a b}, q a ∈ F₁ → q b ∈ F₂ → span ℝ {q a, q b} ≤ F₁ ⊔ F₂ := fun h h' =>
    span_le.2 (by rintro _ (rfl | rfl); exacts [l1 h, l2 h'])
  obtain ⟨r, y, hy, e1⟩ := mem_span_insert.1 (k1 hxK)
  obtain ⟨r', y', hy', e2⟩ := mem_span_insert.1 (k2 hxK)
  obtain ⟨r'', y'', hy'', e3⟩ := mem_span_insert.1 (k3 hxK)
  have same : ∀ {r r' : ℝ} {y y' : Q}, y ∈ F₁ ⊔ F₂ → y' ∈ F₁ ⊔ F₂ → q x = r • q t + y → q x = r' • q t + y' →
      y = y' := by
    intro r r' y y' hy hy' h h'
    have : (r - r') • q t + 0 ∈ F₁ ⊔ F₂ := by
      have : (r - r') • q t + 0 = y' - y := by
        rw [sub_smul, add_zero, sub_eq_sub_iff_add_eq_add, ← h, add_comm, ← h']
      rw [this]
      exact sub_mem hy' hy
    have := mem_of_smul_add htF (zero_mem _) this
    rw [h, (by linarith : r = r')] at h'
    exact add_left_cancel h'
  have s1 := same (hle h1 g1 hy) (hle h2 g1 hy') e1 e2
  have s2 := same (hle h1 g1 hy) (hle h1 g2 hy'') e1 e3
  subst s1
  subst s2
  have hb₁F : q b₁ ∉ F₁ := fun h => key b₁ hb₁ g3 h g1
  have ha₁F : q a₁ ∉ F₂ := key a₁ ha₁ h3 h1
  have a1b1 : a₁ ≠ b₁ := fun h => hb₁F (h ▸ h1)
  have a2b1 : a₂ ≠ b₁ := fun h => hb₁F (h ▸ h2)
  have a1b2 : a₁ ≠ b₂ := fun h => ha₁F (h ▸ g2)
  have m1 : q a₁ ∈ span ℝ {q a₁, q b₁} := subset_span (by simp)
  have m2 : q b₁ ∈ span ℝ {q a₁, q b₁} := subset_span (by simp)
  have n1 : span ℝ {q a₁, q b₁} ≠ span ℝ {q a₂, q b₁} := by
    intro h
    have : q a₂ ∈ span ℝ {q a₁, q b₁} := by rw [h]; exact subset_span (by simp)
    apply hb₁F
    rw [← line_eq hS ha₁ ha₂ h5 hF₁ h1 h2, line_eq hS ha₁ ha₂ h5 (fr_pair' hS ha₁ hb₁ a1b1) m1 this]
    exact m2
  have n2 : span ℝ {q a₁, q b₁} ≠ span ℝ {q a₁, q b₂} := by
    intro h
    have : q b₂ ∈ span ℝ {q a₁, q b₁} := by rw [h]; exact subset_span (by simp)
    apply ha₁F
    rw [← line_eq hS hb₁ hb₂ g5 hF₂ g1 g2, line_eq hS hb₁ hb₂ g5 (fr_pair' hS ha₁ hb₁ a1b1) m2 this]
    exact m1
  have i1 := inf_line (fr_pair' hS ha₁ hb₁ a1b1) (fr_pair' hS ha₂ hb₁ a2b1) n1 (hS.1 b₁ hb₁) m2
    (subset_span (by simp))
  have i2 := inf_line (fr_pair' hS ha₁ hb₁ a1b1) (fr_pair' hS ha₁ hb₂ a1b2) n2 (hS.1 a₁ ha₁) m1
    (subset_span (by simp))
  have j1 : y ∈ span ℝ {q b₁} := by rw [← i1]; exact ⟨hy, hy'⟩
  have j2 : y ∈ span ℝ {q a₁} := by rw [← i2]; exact ⟨hy, hy''⟩
  obtain ⟨s, rfl⟩ := mem_span_singleton.1 j2
  have hs : s = 0 := by
    by_contra hs
    exact a1b1 (hS.2 a₁ ha₁ b₁ hb₁ ((smul_mem_iff _ hs).1 j1))
  refine hxt (hS.2 x hx t ht (mem_span_singleton.2 ⟨r, ?_⟩))
  rw [e1, hs, zero_smul, add_zero]

end GAM
