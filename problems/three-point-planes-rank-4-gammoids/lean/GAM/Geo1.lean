import GAM.Lin

/-! # Steps 1 and 2: an element on at most two long lines, and the plane of the light elements. -/

namespace GAM
open Submodule Module

variable {V Q Q' : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Q'] [Module ℝ Q']

theorem finrank_span_singleton_le (v : Q) : finrank ℝ (span ℝ {v}) ≤ 1 := by
  simpa using finrank_span_le_card (R := ℝ) ({v} : Set Q)

/-- A plane with exactly three elements `a, b, c`. -/
def ThreePt (q : V → Q) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ q c ∉ span ℝ {q a, q b} ∧
    ∀ x ∈ S, q x ∈ span ℝ {q c, q a, q b} → x = a ∨ x = b ∨ x = c

/-- Two lines with at least three elements each cover everything. -/
def TwoLines (q : V → Q) (S : Finset V) : Prop :=
  ∃ L₁ L₂ : Submodule ℝ Q, finrank ℝ L₁ = 2 ∧ finrank ℝ L₂ = 2 ∧ 3 ≤ (on q S L₁).card ∧
    3 ≤ (on q S L₂).card ∧ ∀ x ∈ S, q x ∈ L₁ ∨ q x ∈ L₂

/-- `𝓗` is the set of long lines through `v`. -/
def Heavy (q : V → Q) (S : Finset V) (v : V) (𝓗 : Finset (Submodule ℝ Q)) : Prop :=
  ∀ L, L ∈ 𝓗 ↔ finrank ℝ L = 2 ∧ q v ∈ L ∧ 3 ≤ (on q S L).card

/-- The line through `v` and `x` has no other element. -/
def Light (q : V → Q) (S : Finset V) (v x : V) : Prop :=
  x ≠ v ∧ ∀ y ∈ S, q y ∈ span ℝ {q v, q x} → y = v ∨ y = x

variable [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Q']

theorem exists_heavy {q : V → Q} (hq : Ineq q) {S : Finset V} (hS : Simple q S)
    (hr : 4 ≤ finrank ℝ (span ℝ (q '' (S : Set V)))) : ∃ v ∈ S, ∃ 𝓗, 𝓗.card ≤ 2 ∧ Heavy q S v 𝓗 := by
  classical
  let 𝓛 := (lines q S).filter fun L => 3 ≤ (on q S L).card
  have h𝓛 : ∀ L, L ∈ 𝓛 ↔ finrank ℝ L = 2 ∧ 3 ≤ (on q S L).card := by
    intro L
    rw [Finset.mem_filter, mem_lines]
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, h⟩
      exact ⟨fr_pair' hS ha hb hab, h⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (on q S L).card)
      rw [mem_on] at ha hb
      exact ⟨⟨a, ha.1, b, hb.1, hab, line_eq hS ha.1 hb.1 hab h2 ha.2 hb.2⟩, h3⟩
  have h1 := hq S hS 𝓛 fun L hL => ((h𝓛 L).1 hL).1
  suffices ∃ v ∈ S, (𝓛.filter fun L => q v ∈ L).card ≤ 2 by
    obtain ⟨v, hv, h⟩ := this
    exact ⟨v, hv, _, h, fun L => by rw [Finset.mem_filter, h𝓛]; tauto⟩
  by_contra hcon
  push Not at hcon
  have h2 : ∑ v ∈ S, (𝓛.filter fun L => q v ∈ L).card = ∑ L ∈ 𝓛, (on q S L).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := 𝓛) (fun v L => q v ∈ L)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine Finset.sum_congr rfl fun L _ => ?_
    congr 1
  have h3 : S.card * 3 ≤ ∑ v ∈ S, (𝓛.filter fun L => q v ∈ L).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun v hv => hcon v hv
  have h4 : ∑ L ∈ 𝓛, (on q S L).card ≤ 3 * ∑ L ∈ 𝓛, ((on q S L).card - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun L hL => ?_
    have := ((h𝓛 L).1 hL).2
    omega
  omega

theorem heavy_of_not_light {q : V → Q} {S : Finset V} (hS : Simple q S) {v : V} (hv : v ∈ S)
    {𝓗 : Finset (Submodule ℝ Q)} (h𝓗 : Heavy q S v 𝓗) {x : V} (hx : x ∈ S) (hxv : x ≠ v)
    (h : ¬ Light q S v x) : span ℝ {q v, q x} ∈ 𝓗 := by
  have h : ∃ y ∈ S, q y ∈ span ℝ {q v, q x} ∧ y ≠ v ∧ y ≠ x := by
    by_contra hh
    push Not at hh
    refine h ⟨hxv, fun y hy hl => ?_⟩
    by_contra h3
    push Not at h3
    exact h3.2 (hh y hy hl h3.1)
  obtain ⟨y, hy, hl, h1, h2⟩ := h
  exact (h𝓗 _).2 ⟨fr_pair' hS hv hx hxv.symm, subset_span (by simp), Finset.two_lt_card.2
    ⟨v, mem_on.2 ⟨hv, subset_span (by simp)⟩, x, mem_on.2 ⟨hx, subset_span (by simp)⟩, y, mem_on.2 ⟨hy, hl⟩,
      hxv.symm, h1.symm, h2.symm⟩⟩

/-- A light element is on no long line through `v`. -/
theorem not_light {q : V → Q} {S : Finset V} (hS : Simple q S) {v : V} (hv : v ∈ S)
    {𝓗 : Finset (Submodule ℝ Q)} (h𝓗 : Heavy q S v 𝓗) {x : V} (hx : x ∈ S) (h : Light q S v x)
    {L : Submodule ℝ Q} (hL : L ∈ 𝓗) : q x ∉ L := by
  classical
  intro hxL
  obtain ⟨h1, h2, h3⟩ := (h𝓗 L).1 hL
  have h4 := line_eq hS hv hx h.1.symm h1 h2 hxL
  have : (on q S L) ⊆ {v, x} := by
    intro y hy
    rw [mem_on, ← h4] at hy
    simpa using h.2 y hy.1 hy.2
  have := Finset.card_le_card this
  have := Finset.card_le_two (a := v) (b := x)
  omega

omit [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Q'] in
theorem mem_of_map {f : Q →ₗ[ℝ] Q'} {v : Q} (hf : LinearMap.ker f = span ℝ {v}) {y : Q} {s : Set Q}
    (h : f y ∈ span ℝ (f '' s)) : y ∈ span ℝ (insert v s) := by
  rw [← map_span] at h
  obtain ⟨z, hz, hzy⟩ := h
  have : y - z ∈ span ℝ {v} := by rw [← hf, LinearMap.mem_ker, map_sub, hzy, sub_self]
  rw [span_insert]
  exact mem_sup.2 ⟨y - z, this, z, hz, by abel⟩

omit [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Q'] in
theorem map_of_mem {f : Q →ₗ[ℝ] Q'} {v : Q} (hf : LinearMap.ker f = span ℝ {v}) {y : Q} {s : Set Q}
    (h : y ∈ span ℝ (insert v s)) : f y ∈ span ℝ (f '' s) := by
  obtain ⟨a, z, hz, rfl⟩ := mem_span_insert.1 h
  have : f v = 0 := by rw [← LinearMap.mem_ker, hf]; exact mem_span_singleton_self v
  rw [map_add, map_smul, this, smul_zero, zero_add, ← map_span]
  exact mem_map_of_mem hz

theorem fr_comap {f : Q →ₗ[ℝ] Q'} {v : Q} (hf : LinearMap.ker f = span ℝ {v}) (W : Submodule ℝ Q') :
    finrank ℝ (W.comap f) ≤ finrank ℝ W + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (W.comap f))
  have h1 : finrank ℝ (LinearMap.range (f.domRestrict (W.comap f))) ≤ finrank ℝ W :=
    finrank_mono (by rintro _ ⟨x, rfl⟩; exact x.2)
  have h2 : finrank ℝ (LinearMap.ker (f.domRestrict (W.comap f))) ≤ 1 := by
    rw [LinearMap.ker_domRestrict, ← finrank_map_subtype_eq, map_comap_subtype]
    refine (finrank_mono inf_le_right).trans ?_
    rw [hf]
    exact finrank_span_singleton_le v
  omega

theorem light_plane {q : V → Q} {S : Finset V} (hS : Simple q S) {v : V} (hv : v ∈ S)
    {𝓗 : Finset (Submodule ℝ Q)} (hc : 𝓗.card ≤ 2) (h𝓗 : Heavy q S v 𝓗)
    {f : Q →ₗ[ℝ] Q'} (hf : LinearMap.ker f = span ℝ {q v}) (hfq : Ineq (f ∘ q)) (hno : ¬ ThreePt q S) :
    finrank ℝ (span ℝ (insert (q v) (q '' {x | x ∈ S ∧ Light q S v x}))) ≤ 3 := by
  classical
  by_contra hcon
  let T := S.filter (Light q S v)
  have hT : ∀ x, x ∈ T ↔ x ∈ S ∧ Light q S v x := fun x => Finset.mem_filter
  have hTe : {x | x ∈ S ∧ Light q S v x} = (T : Set V) := by ext x; simp [T]
  rw [hTe] at hcon
  have h3 : 3 ≤ finrank ℝ (span ℝ ((f ∘ q) '' (T : Set V))) := by
    have h1 : span ℝ (insert (q v) (q '' (T : Set V))) ≤ (span ℝ ((f ∘ q) '' (T : Set V))).comap f := by
      intro y hy
      rw [mem_comap, Set.image_comp]
      exact map_of_mem hf hy
    have := finrank_mono h1
    have := fr_comap hf (span ℝ ((f ∘ q) '' (T : Set V)))
    omega
  have hrep : ∀ L ∈ 𝓗, ∃ r ∈ S, q r ∈ L ∧ r ≠ v := by
    intro L hL
    obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (by have := ((h𝓗 L).1 hL).2.2; omega : 1 < (on q S L).card) v
    exact ⟨a, (mem_on.1 ha).1, (mem_on.1 ha).2, hav⟩
  have : Nonempty V := ⟨v⟩
  choose! r hrS hrL hrv using hrep
  let U := T ∪ 𝓗.image r
  have hU : ∀ x ∈ U, x ∈ S ∧ x ≠ v ∧ (Light q S v x ∨ ∃ L ∈ 𝓗, r L = x) := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨((hT x).1 h).1, ((hT x).1 h).2.1, Or.inl ((hT x).1 h).2⟩
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hrS L hL, hrv L hL, Or.inr ⟨L, hL, rfl⟩⟩
  have hUs : Simple (f ∘ q) U := by
    refine ⟨fun a ha h0 => ?_, fun a ha b hb hab => ?_⟩
    · have : q a ∈ span ℝ {q v} := by rw [← hf]; exact h0
      exact (hU a ha).2.1 (hS.2 a (hU a ha).1 v hv this)
    · have hab : q a ∈ span ℝ {q v, q b} := mem_of_map hf (by simpa using hab)
      obtain ⟨haS, hav, ha⟩ := hU a ha
      obtain ⟨hbS, hbv, hb⟩ := hU b hb
      rcases hb with hb | ⟨L, hL, rfl⟩
      · exact (hb.2 a haS hab).resolve_left hav
      · obtain ⟨h1, h2, -⟩ := (h𝓗 L).1 hL
        rw [line_eq hS hv hbS hbv.symm h1 h2 (hrL L hL)] at hab
        rcases ha with ha | ⟨L', hL', rfl⟩
        · exact (not_light hS hv h𝓗 haS ha hL hab).elim
        · obtain ⟨h1', h2', -⟩ := (h𝓗 L').1 hL'
          rw [← line_eq hS hv haS hav.symm h1 h2 hab, line_eq hS hv haS hav.symm h1' h2' (hrL L' hL')]
  have hUc : U.card < T.card + 3 := by
    have : U.card ≤ _ := Finset.card_union_le T (𝓗.image r)
    have := Finset.card_image_le (s := 𝓗) (f := r)
    omega
  obtain ⟨a, ha, b, hb, hab, hx⟩ := ordinary hfq hUs Finset.subset_union_left h3 hUc
  obtain ⟨haS, hal⟩ := (hT a).1 ha
  obtain ⟨hbS, hbl⟩ := (hT b).1 hb
  refine hno ⟨v, hv, a, haS, b, hbS, hal.1.symm, fun h => ?_, fun x hxS hxl => ?_⟩
  · rcases hal.2 b hbS h with h | h
    · exact hbl.1 h
    · exact hab h.symm
  have key : ∀ y, q y ∈ span ℝ {q b, q v, q a} → (f ∘ q) y ∈ span ℝ {(f ∘ q) a, (f ∘ q) b} := by
    intro y hy
    have : q y ∈ span ℝ (insert (q v) {q a, q b}) := by
      convert hy using 2
      ext z; simp; tauto
    simpa [Set.image_pair] using map_of_mem hf this
  by_cases hxv : x = v
  · exact Or.inl hxv
  by_cases hxl' : Light q S v x
  · rcases hx x (Finset.mem_union_left _ ((hT x).2 ⟨hxS, hxl'⟩)) (key x hxl) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exfalso
    have hL := heavy_of_not_light hS hv h𝓗 hxS hxv hxl'
    set L := span ℝ {q v, q x} with hLdef
    have hr : q (r L) ∈ span ℝ {q b, q v, q a} := by
      have : L ≤ span ℝ {q b, q v, q a} := span_le.2 (by
        rintro _ (rfl | rfl)
        · exact subset_span (by simp)
        · exact hxl)
      exact this (hrL L hL)
    rcases hx (r L) (Finset.mem_union_right _ (Finset.mem_image_of_mem r hL)) (key _ hr) with h | h
    · exact not_light hS hv h𝓗 haS hal hL (h ▸ hrL L hL)
    · exact not_light hS hv h𝓗 hbS hbl hL (h ▸ hrL L hL)

end GAM
