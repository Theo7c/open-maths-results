import GAM.Linking
import GAM.Geo

/-! # From gammoids to vector configurations and back: the final theorem. -/

namespace GAM
open Submodule Module

universe w

section
variable {V : Type w} [Finite V] {Q : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]

omit [Finite V] in
theorem card_eq_finrank {q : V → Q} {B : Finset V} (h : LinearIndepOn ℝ q (B : Set V)) :
    finrank ℝ (span ℝ (q '' (B : Set V))) = B.card := by
  have := finrank_span_eq_card h
  rw [Set.image_eq_range]
  simpa using this

theorem greatest_finrank (q : V → Q) (W : Set V) :
    IsGreatest {k : ℕ | ∃ B : Finset V, (B : Set V) ⊆ W ∧ B.card = k ∧ LinearIndepOn ℝ q (B : Set V)}
      (finrank ℝ (span ℝ (q '' W))) := by
  classical
  constructor
  · obtain ⟨b, hbW, -, hs, hb⟩ := exists_linearIndepOn_extension (K := ℝ) (v := q) (s := ∅) (t := W)
      (linearIndepOn_empty _ _) (Set.empty_subset _)
    obtain ⟨B, rfl⟩ := (Set.toFinite b).exists_finset_coe
    refine ⟨B, hbW, ?_, hb⟩
    have he : span ℝ (q '' (B : Set V)) = span ℝ (q '' W) :=
      le_antisymm (span_mono (Set.image_mono hbW)) (span_le.2 hs)
    rw [← card_eq_finrank hb, he]
  · rintro k ⟨B, hBW, rfl, hB⟩
    rw [← card_eq_finrank hB]
    exact finrank_mono (span_mono (Set.image_mono hBW))

/-- `q` represents `M`. -/
def Rep (M : Matroid V) (q : V → Q) : Prop := ∀ W ⊆ M.E, M.eRk W = (finrank ℝ (span ℝ (q '' W)) : ℕ∞)

/-- The flat cut out by a subspace. -/
def fl (M : Matroid V) (q : V → Q) (L : Submodule ℝ Q) : Set V := {x | x ∈ M.E ∧ q x ∈ L}

variable {M : Matroid V} {q : V → Q}

omit [Finite V] in
theorem span_fl_le (L : Submodule ℝ Q) : span ℝ (q '' fl M q L) ≤ L :=
  span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)

omit [Finite V] in
theorem fl_isFlat (h : Rep M q) (L : Submodule ℝ Q) : M.IsFlat (fl M q L) := by
  refine ⟨fun I X hI hX x hx => ?_, fun x hx => hx.1⟩
  have hXE := hX.subset_ground
  refine ⟨hXE hx, ?_⟩
  have h1 := hX.eRk_eq_eRk
  rw [h I (hX.subset.trans hXE), h X hXE, Nat.cast_inj] at h1
  have h2 := eq_of_le_of_finrank_eq (span_mono (Set.image_mono hX.subset)) h1
  have h3 : q x ∈ span ℝ (q '' I) := by rw [h2]; exact subset_span ⟨x, hx, rfl⟩
  exact span_fl_le L (span_mono (Set.image_mono hI.subset) h3)

omit [Finite V] in
theorem eq_fl (h : Rep M q) {F : Set V} (hF : M.IsFlat F) : F = fl M q (span ℝ (q '' F)) := by
  refine Set.Subset.antisymm (fun x hx => ⟨hF.subset_ground hx, subset_span ⟨x, hx, rfl⟩⟩) ?_
  rintro x ⟨hxE, hx⟩
  by_contra hxF
  have h1 := M.eRk_insert_eq_add_one (e := x) (X := F) ⟨hxE, by rwa [hF.closure]⟩
  rw [h F hF.subset_ground, h _ (Set.insert_subset hxE hF.subset_ground), Set.image_insert_eq,
    span_insert_eq_span hx] at h1
  have : finrank ℝ (span ℝ (q '' F)) = finrank ℝ (span ℝ (q '' F)) + 1 := by exact_mod_cast h1
  omega

omit [Finite V] in
theorem fl_rank (h : Rep M q) {L : Submodule ℝ Q} {s : Set V} (hs : s ⊆ fl M q L) (hL : L ≤ span ℝ (q '' s))
    {k : ℕ} (hk : finrank ℝ L = k) : IsFlatOfRank M k (fl M q L) := by
  refine ⟨fl_isFlat h L, ?_⟩
  have he : span ℝ (q '' fl M q L) = L := le_antisymm (span_fl_le L) (hL.trans (span_mono (Set.image_mono hs)))
  rw [h _ (fun x hx => hx.1), he, hk]

/-- A maximal simple subset meets every parallel class. -/
theorem exists_reps (M : Matroid V) (q : V → Q) : ∃ S : Finset V, (S : Set V) ⊆ M.E ∧ Simple q S ∧
    ∀ x ∈ M.E, q x ≠ 0 → ∃ s ∈ S, span ℝ {q x} = span ℝ {q s} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset V => (S : Set V) ⊆ M.E ∧ Simple q S) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp, by simp⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  refine ⟨S, hS.1, hS.2, fun x hx hx0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hpar : ∀ y z : V, q y ≠ 0 → q y ∈ span ℝ {q z} → span ℝ {q y} = span ℝ {q z} := by
    intro y z hy h
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).2 h) ?_
    rw [finrank_span_singleton hy]
    exact finrank_span_singleton_le _
  have hxS : x ∉ S := fun h => hcon x h rfl
  have := hmax (insert x S) ⟨by
    rw [Finset.coe_insert]
    exact Set.insert_subset hx hS.1, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [Finset.card_insert_of_notMem hxS] at this
    omega
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hx0
    · exact hS.2.1 a ha
  · rcases Finset.mem_insert.1 ha with e | ha' <;> rcases Finset.mem_insert.1 hb with e' | hb'
    · exact e.trans e'.symm
    · subst e
      exact (hcon b hb' (hpar _ _ hx0 hab)).elim
    · subst e'
      exact (hcon a ha' (hpar _ _ (hS.2.1 a ha') hab).symm).elim
    · exact hS.2.2 a ha' b hb' hab

omit [Finite V] in
theorem numPoints_fl (h : Rep M q) {S : Finset V} (hSE : (S : Set V) ⊆ M.E) (hS : Simple q S)
    (hrep : ∀ x ∈ M.E, q x ≠ 0 → ∃ s ∈ S, span ℝ {q x} = span ℝ {q s}) (L : Submodule ℝ Q) :
    numPoints M (fl M q L) = (on q S L).card := by
  have hset : {p : Set V | IsFlatOfRank M 1 p ∧ p ⊆ fl M q L} =
      (fun s => fl M q (span ℝ {q s})) '' (on q S L : Set V) := by
    ext p
    constructor
    · rintro ⟨⟨hp, hp1⟩, hpL⟩
      rw [h p hp.subset_ground] at hp1
      have hp1 : finrank ℝ (span ℝ (q '' p)) = 1 := by exact_mod_cast hp1
      obtain ⟨x, hx, hx0⟩ : ∃ x ∈ p, q x ≠ 0 := by
        by_contra hh
        push Not at hh
        have : span ℝ (q '' p) = ⊥ := by
          rw [span_eq_bot]
          rintro _ ⟨x, hx, rfl⟩
          exact hh x hx
        rw [this, finrank_bot] at hp1
        omega
      obtain ⟨s, hs, hxs⟩ := hrep x (hp.subset_ground hx) hx0
      have h1 : span ℝ {q x} = span ℝ (q '' p) := by
        refine eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).2 (subset_span ⟨x, hx, rfl⟩)) ?_
        rw [hp1, finrank_span_singleton hx0]
      have h2 : p = fl M q (span ℝ {q s}) := by
        rw [← hxs, h1]
        exact eq_fl h hp
      refine ⟨s, Finset.mem_coe.2 (mem_on.2 ⟨hs, ?_⟩), h2.symm⟩
      have : s ∈ p := by rw [h2]; exact ⟨hSE hs, mem_span_singleton_self _⟩
      exact (hpL this).2
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsS, hsL⟩ := mem_on.1 (Finset.mem_coe.1 hs)
      refine ⟨fl_rank h (s := {s}) ?_ (by simp) (finrank_span_singleton (hS.1 s hsS)), fun x hx => ⟨hx.1, ?_⟩⟩
      · rintro _ rfl
        exact ⟨hSE hsS, mem_span_singleton_self _⟩
      · exact (span_singleton_le_iff_mem _ _).2 hsL hx.2
  rw [numPoints, hset, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro s hs t ht hst
  have hst : fl M q (span ℝ {q s}) = fl M q (span ℝ {q t}) := hst
  have hs := (mem_on.1 (Finset.mem_coe.1 hs)).1
  have ht := (mem_on.1 (Finset.mem_coe.1 ht)).1
  have : s ∈ fl M q (span ℝ {q t}) := by
    rw [← hst]
    exact ⟨hSE hs, mem_span_singleton_self _⟩
  exact hS.2 s hs t ht this.2

/-- Back from vectors to the matroid. -/
theorem back (h : Rep M q) (hr : M.eRank = 4) {S : Finset V} (hSE : (S : Set V) ⊆ M.E) (hS : Simple q S)
    (hrep : ∀ x ∈ M.E, q x ≠ 0 → ∃ s ∈ S, span ℝ {q x} = span ℝ {q s})
    (hres : ThreePt q S ∨ TwoLines q S) : HasThreePointPlane M ∨ IsUnionOfTwoSkewLongLines M := by
  classical
  rcases hres with ⟨a, ha, b, hb, c, hc, hab, hcab, hx⟩ | ⟨L₁, L₂, h1, h2, h3, h4, hcov⟩
  · left
    refine ⟨fl M q (span ℝ {q c, q a, q b}), fl_rank h (s := {c, a, b}) ?_ ?_ ?_, ?_⟩
    · rintro _ (rfl | rfl | rfl)
      exacts [⟨hSE hc, subset_span (by simp)⟩, ⟨hSE ha, subset_span (by simp)⟩, ⟨hSE hb, subset_span (by simp)⟩]
    · simp [Set.image_insert_eq]
    · rw [fr_insert hcab, fr_pair' hS ha hb hab]
    · rw [numPoints_fl h hSE hS hrep, Finset.card_eq_three]
      refine ⟨a, b, c, hab, ?_, ?_, ?_⟩
      · rintro rfl; exact hcab (subset_span (by simp))
      · rintro rfl; exact hcab (subset_span (by simp))
      · ext x
        rw [mem_on]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun hh => hx x hh.1 hh.2
        · rintro (rfl | rfl | rfl)
          exacts [⟨ha, subset_span (by simp)⟩, ⟨hb, subset_span (by simp)⟩, ⟨hc, subset_span (by simp)⟩]
  · right
    have long : ∀ L : Submodule ℝ Q, finrank ℝ L = 2 → 3 ≤ (on q S L).card → IsLongLine M (fl M q L) := by
      intro L hL hL3
      refine ⟨?_, by rwa [numPoints_fl h hSE hS hrep]⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (on q S L).card)
      rw [mem_on] at ha hb
      refine fl_rank h (s := {a, b}) ?_ ?_ hL
      · rintro _ (rfl | rfl)
        exacts [⟨hSE ha.1, ha.2⟩, ⟨hSE hb.1, hb.2⟩]
      · rw [Set.image_pair, line_eq hS ha.1 hb.1 hab hL ha.2 hb.2]
    have hE : M.E = fl M q L₁ ∪ fl M q L₂ := by
      refine Set.Subset.antisymm (fun x hx => ?_) (Set.union_subset (fun x hx => hx.1) fun x hx => hx.1)
      by_cases hx0 : q x = 0
      · exact Or.inl ⟨hx, by rw [hx0]; exact zero_mem _⟩
      obtain ⟨s, hs, hxs⟩ := hrep x hx hx0
      have hmem : ∀ L : Submodule ℝ Q, q s ∈ L → q x ∈ L := by
        intro L hsL
        have : q x ∈ span ℝ {q s} := by rw [← hxs]; exact mem_span_singleton_self _
        exact (span_singleton_le_iff_mem _ _).2 hsL this
      rcases hcov s hs with hh | hh
      · exact Or.inl ⟨hx, hmem _ hh⟩
      · exact Or.inr ⟨hx, hmem _ hh⟩
    refine ⟨_, _, long L₁ h1 h3, long L₂ h2 h4, ?_, hE⟩
    rw [← hE, M.eRk_ground, hr]

end

/-- **Conjecture 3.2 of arXiv:2611.20960v2 is true.** -/
theorem gam_full : Statement.{w} := by
  intro V _ M ⟨A, X, hG⟩ hr
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx0, hxd⟩ := exists_generic (Adj A)
  have hx : Gen (Adj A) x := ⟨hx0, hxd⟩
  let ρ := rows x (cpl X)
  have hT : Tight ρ := hx.tight (fun _ => Or.inl rfl) _
  have hRep : Rep M (vec ρ) := by
    intro W hW
    have h1 := hG W hW
    have h2 : {k : ℕ | LinkedInto A X W k} =
        {k : ℕ | ∃ B : Finset V, (B : Set V) ⊆ W ∧ B.card = k ∧ LinearIndepOn ℝ (vec ρ) (B : Set V)} := by
      ext k
      exact linked_iff hx W k
    rw [h2] at h1
    rw [← h1.unique (greatest_finrank (vec ρ) W), ENat.natCast_toNat]
    exact ((M.eRk_le_encard W).trans_lt (Set.toFinite W).encard_lt_top).ne
  obtain ⟨S, hSE, hS, hrep⟩ := exists_reps M (vec ρ)
  refine back hRep hr hSE hS hrep (geo hT.ineq hS ?_ ?_)
  · have h1 := hRep M.E subset_rfl
    rw [M.eRk_ground, hr] at h1
    have h1 : 4 = finrank ℝ (span ℝ (vec ρ '' M.E)) := by exact_mod_cast h1
    rw [h1]
    refine finrank_mono (span_le.2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy0 : vec ρ y = 0
    · rw [hy0]; exact zero_mem _
    obtain ⟨s, hs, hys⟩ := hrep y hy hy0
    have h2 : vec ρ y ∈ span ℝ {vec ρ s} := by rw [← hys]; exact mem_span_singleton_self _
    exact span_mono (by rintro _ rfl; exact ⟨s, hs, rfl⟩) h2
  · intro v hv
    exact ⟨_, inferInstance, inferInstance, inferInstance, cmap ρ v, ker_cmap ρ v,
      (hT.contr (hS.1 v hv)).ineq⟩

end GAM

#print axioms GAM.gam_full
