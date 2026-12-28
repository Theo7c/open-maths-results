import Mathlib

/-! # Points and lines of a finite vector configuration; de Bruijn-Erdos plus the inequality. -/

namespace GAM
open Submodule Module

variable {V Q : Type*} [AddCommGroup Q] [Module ℝ Q]

/-- No zero vectors and no two parallel ones. -/
def Simple (q : V → Q) (S : Finset V) : Prop :=
  (∀ a ∈ S, q a ≠ 0) ∧ ∀ a ∈ S, ∀ b ∈ S, q a ∈ span ℝ {q b} → a = b

open Classical in
/-- Members of `S` in the subspace `L`. -/
noncomputable def on (q : V → Q) (S : Finset V) (L : Submodule ℝ Q) : Finset V := S.filter fun a => q a ∈ L

theorem mem_on {q : V → Q} {S : Finset V} {L : Submodule ℝ Q} {a : V} : a ∈ on q S L ↔ a ∈ S ∧ q a ∈ L := by
  simp [on]

/-- The inequality of Chen and Li (Lemma 1 of the written proof) for every simple subconfiguration. -/
def Ineq (q : V → Q) : Prop :=
  ∀ S, Simple q S → ∀ 𝓛 : Finset (Submodule ℝ Q), (∀ L ∈ 𝓛, finrank ℝ L = 2) →
    ∑ L ∈ 𝓛, ((on q S L).card - 2) + finrank ℝ (span ℝ (q '' (S : Set V))) ≤ S.card

theorem Simple.mono {q : V → Q} {S T : Finset V} (h : Simple q T) (hs : S ⊆ T) : Simple q S :=
  ⟨fun a ha => h.1 a (hs ha), fun a ha b hb => h.2 a (hs ha) b (hs hb)⟩

variable [FiniteDimensional ℝ Q]

theorem fr_insert {s : Set Q} {v : Q} (h : v ∉ span ℝ s) :
    finrank ℝ (span ℝ (insert v s)) = finrank ℝ (span ℝ s) + 1 := by
  have h0 : v ≠ 0 := fun h0 => h (h0 ▸ zero_mem _)
  have h1 : span ℝ {v} ⊓ span ℝ s = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx
    by_cases hc : c = 0
    · simp [hc]
    · exact (h ((smul_mem_iff _ hc).1 hx')).elim
  have := finrank_sup_add_finrank_inf_eq (span ℝ {v}) (span ℝ s)
  rw [h1, finrank_bot, finrank_span_singleton h0] at this
  rw [span_insert]
  omega

theorem fr_pair {u v : Q} (hu : u ≠ 0) (hv : v ∉ span ℝ {u}) : finrank ℝ (span ℝ {v, u}) = 2 := by
  rw [fr_insert hv, finrank_span_singleton hu]

theorem fr_pair' {q : V → Q} {S : Finset V} (h : Simple q S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : finrank ℝ (span ℝ {q a, q b}) = 2 :=
  fr_pair (h.1 b hb) fun hh => hab (h.2 a ha b hb hh)

theorem line_eq {q : V → Q} {S : Finset V} (h : Simple q S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) {L : Submodule ℝ Q} (hL : finrank ℝ L = 2) (h1 : q a ∈ L) (h2 : q b ∈ L) :
    span ℝ {q a, q b} = L :=
  eq_of_le_of_finrank_eq (span_le.2 (by rintro _ (rfl | rfl) <;> assumption))
    (by rw [hL, fr_pair' h ha hb hab])

/-- Two different planes (of vectors) sharing a nonzero vector meet exactly in its multiples. -/
theorem inf_line {L M : Submodule ℝ Q} (hL : finrank ℝ L = 2) (hM : finrank ℝ M = 2) (h : L ≠ M)
    {a : Q} (ha : a ≠ 0) (h1 : a ∈ L) (h2 : a ∈ M) : L ⊓ M = span ℝ {a} := by
  symm
  refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).2 ⟨h1, h2⟩) ?_
  rw [finrank_span_singleton ha]
  have : L ⊓ M < L := by
    refine lt_of_le_of_ne inf_le_left fun hh => h ?_
    exact eq_of_le_of_finrank_eq (inf_eq_left.1 hh) (hL.trans hM.symm)
  have := finrank_lt_finrank_of_lt this
  omega

open Classical in
/-- The lines spanned by two members of `U`. -/
noncomputable def lines (q : V → Q) (U : Finset V) : Finset (Submodule ℝ Q) :=
  U.offDiag.image fun p => span ℝ {q p.1, q p.2}

theorem mem_lines {q : V → Q} {U : Finset V} {L : Submodule ℝ Q} :
    L ∈ lines q U ↔ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ span ℝ {q a, q b} = L := by
  simp [lines, and_assoc]

/-- de Bruijn-Erdos. -/
theorem card_le_lines {q : V → Q} {U : Finset V} (hU : Simple q U)
    (hr : 3 ≤ finrank ℝ (span ℝ (q '' (U : Set V)))) : U.card ≤ (lines q U).card := by
  classical
  have hout : ∀ L : Submodule ℝ Q, finrank ℝ L = 2 → ∃ a ∈ U, q a ∉ L := by
    intro L hL
    by_contra h
    push Not at h
    have := finrank_mono (span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) :
      span ℝ (q '' (U : Set V)) ≤ L)
    omega
  have hf : ∀ L ∈ lines q U, finrank ℝ L = 2 := by
    intro L hL
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_lines.1 hL
    exact fr_pair' hU ha hb hab
  letI : Membership U (lines q U) := ⟨fun L a => q a ∈ (L : Submodule ℝ Q)⟩
  letI : Configuration.HasLines U (lines q U) :=
    { exists_point := fun L => by
        obtain ⟨a, ha, h⟩ := hout L (hf L L.2)
        exact ⟨⟨a, ha⟩, h⟩
      exists_line := fun p => by
        have hne : ∃ a ∈ U, a ≠ p := by
          by_contra h
          push Not at h
          have : finrank ℝ (span ℝ (q '' (U : Set V))) ≤ finrank ℝ (span ℝ {q p}) :=
            finrank_mono (span_mono (by rintro _ ⟨a, ha, rfl⟩; rw [h a ha]; rfl))
          rw [finrank_span_singleton (hU.1 p p.2)] at this
          omega
        obtain ⟨a, ha, hap⟩ := hne
        obtain ⟨c, hc, hcl⟩ := hout _ (fr_pair' hU ha p.2 hap)
        have hac : a ≠ c := by
          rintro rfl; exact hcl (subset_span (by simp))
        refine ⟨⟨span ℝ {q a, q c}, mem_lines.2 ⟨a, ha, c, hc, hac, rfl⟩⟩, fun h => hcl ?_⟩
        rw [line_eq hU ha p.2 hap (fr_pair' hU ha hc hac) (subset_span (by simp)) h]
        exact subset_span (by simp)
      eq_or_eq := fun {p₁ p₂ l₁ l₂} h1 h2 h3 h4 => by
        by_cases h : p₁ = p₂
        · exact Or.inl h
        · have h : (p₁ : V) ≠ p₂ := fun hh => h (Subtype.ext hh)
          right
          apply Subtype.ext
          rw [← line_eq hU p₁.2 p₂.2 h (hf _ l₁.2) h1 h2, ← line_eq hU p₁.2 p₂.2 h (hf _ l₂.2) h3 h4]
      mkLine := fun {p₁ p₂} h => ⟨span ℝ {q p₁, q p₂},
        mem_lines.2 ⟨p₁, p₁.2, p₂, p₂.2, fun hh => h (Subtype.ext hh), rfl⟩⟩
      mkLine_ax := fun {p₁ p₂} h => ⟨subset_span (by simp), subset_span (by simp)⟩ }
  have := Configuration.HasLines.card_le U (lines q U)
  simpa using this

/-- Replaces Sylvester-Gallai and Lemma 2 of the written proof: if `U` is not collinear and `U'` has at most two
more points, then some two points of `U` span a line with no other point of `U'`. -/
theorem ordinary {q : V → Q} (hq : Ineq q) {U U' : Finset V} (hU' : Simple q U') (hs : U ⊆ U')
    (hr : 3 ≤ finrank ℝ (span ℝ (q '' (U : Set V)))) (hc : U'.card < U.card + 3) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ∀ x ∈ U', q x ∈ span ℝ {q a, q b} → x = a ∨ x = b := by
  by_contra h
  push Not at h
  have h1 := card_le_lines (hU'.mono hs) hr
  have h2 := hq U' hU' (lines q U) (by
    intro L hL
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_lines.1 hL
    exact fr_pair' (hU'.mono hs) ha hb hab)
  have h3 : (lines q U).card ≤ ∑ L ∈ lines q U, ((on q U' L).card - 2) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun L hL => ?_
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_lines.1 hL
    obtain ⟨x, hx, hxl, hxa, hxb⟩ := h a ha b hb hab
    have : 2 < (on q U' (span ℝ {q a, q b})).card := Finset.two_lt_card.2
      ⟨a, mem_on.2 ⟨hs ha, subset_span (by simp)⟩, b, mem_on.2 ⟨hs hb, subset_span (by simp)⟩,
        x, mem_on.2 ⟨hx, hxl⟩, hab, hxa.symm, hxb.symm⟩
    omega
  have h4 : finrank ℝ (span ℝ (q '' (U : Set V))) ≤ finrank ℝ (span ℝ (q '' (U' : Set V))) :=
    finrank_mono (span_mono (Set.image_mono (by exact_mod_cast hs)))
  omega

end GAM
