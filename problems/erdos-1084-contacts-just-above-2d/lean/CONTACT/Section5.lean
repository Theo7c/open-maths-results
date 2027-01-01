/-
Section 5 of `contact-theorem.md` (SHA-256 a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218):
"From the pair to a sphere", giving Theorem B.
The singular components of `H[Z]` are handled as minimal supports of positive linear dependences, which avoids
talking about connected components.
Theorem A also needs Sections 6 and 7; Theorem C is Section 8. Erdos problem 1084 is not answered here.
-/
import CONTACT.Section2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false

open Finset ContactSection4

namespace ContactSection5

/-! ### Obtuse systems -/

section Obtuse

variable {P E : Type*} [DecidableEq P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `S` carries a linear dependence with positive coefficients. -/
def Supp (u : P → E) (S : Finset P) : Prop :=
  S.Nonempty ∧ ∃ w : P → ℝ, (∀ x ∈ S, 0 < w x) ∧ ∑ x ∈ S, w x • u x = 0

/-- Distinct vectors of `Z` have nonpositive inner products. -/
def Obtuse (u : P → E) (Z : Finset P) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → inner ℝ (u x) (u y) ≤ 0

variable {u : P → E} {Z : Finset P}

lemma Supp.orth (ho : Obtuse u Z) {S : Finset P} (hS : Supp u S) (hSZ : S ⊆ Z) {z : P}
    (hz : z ∈ Z) (hzS : z ∉ S) : ∀ x ∈ S, inner ℝ (u x) (u z) = 0 := by
  obtain ⟨_, w, hw, h0⟩ := hS
  have h1 : ∑ x ∈ S, w x * inner ℝ (u x) (u z) = 0 := by
    have : inner ℝ (∑ x ∈ S, w x • u x) (u z) = 0 := by rw [h0, inner_zero_left]
    rw [sum_inner] at this
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => (real_inner_smul_left _ _ _).symm
  have h2 : ∀ x ∈ S, w x * inner ℝ (u x) (u z) ≤ 0 := fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (hw x hx).le
      (ho x (hSZ hx) z hz fun H => hzS (H ▸ hx))
  intro x hx
  have h3 := (Finset.sum_eq_zero_iff_of_nonpos h2).1 h1 x hx
  exact (mul_eq_zero.1 h3).resolve_left (hw x hx).ne'

lemma Supp.filter (ho : Obtuse u Z) {S T : Finset P} (hS : Supp u S) (hSZ : S ⊆ Z)
    (hT : Supp u T) (hTZ : T ⊆ Z) {x : P} (hxS : x ∈ S) (hxT : x ∈ T) :
    Supp u (T.filter fun y => y ∈ S) := by
  refine ⟨⟨x, Finset.mem_filter.2 ⟨hxT, hxS⟩⟩, ?_⟩
  obtain ⟨_, w, hw, h0⟩ := hT
  refine ⟨w, fun y hy => hw y (Finset.mem_filter.1 hy).1, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not T fun y => y ∈ S] at h0
  have h1 : inner ℝ (∑ y ∈ T.filter (fun y => y ∈ S), w y • u y)
      (∑ y ∈ T.filter (fun y => y ∉ S), w y • u y) = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_filter.1 hb
    rw [real_inner_smul_left, real_inner_smul_right,
      hS.orth ho hSZ (hTZ hb'.1) hb'.2 a (Finset.mem_filter.1 ha).2]
    ring
  rw [eq_neg_of_add_eq_zero_right h0, inner_neg_right, neg_eq_zero] at h1
  exact inner_self_eq_zero.1 h1

open Classical in
/-- Minimal supports inside `Z` (the vertex sets of the singular components). -/
noncomputable def mins (u : P → E) (Z : Finset P) : Finset (Finset P) :=
  Z.powerset.filter fun S => Supp u S ∧ ∀ T, T ⊂ S → ¬ Supp u T

open Classical in
lemma mem_mins {S : Finset P} :
    S ∈ mins u Z ↔ S ⊆ Z ∧ Supp u S ∧ ∀ T, T ⊂ S → ¬ Supp u T := by
  unfold mins
  rw [Finset.mem_filter, Finset.mem_powerset]

lemma mins_eq (ho : Obtuse u Z) {S T : Finset P} (hS : S ∈ mins u Z) (hT : T ∈ mins u Z) {x : P}
    (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  have key : ∀ {S T : Finset P}, S ∈ mins u Z → T ∈ mins u Z → x ∈ S → x ∈ T → T ⊆ S := by
    intro S T hS hT hxS hxT
    have hS := mem_mins.1 hS
    have hT := mem_mins.1 hT
    have h1 := hS.2.1.filter ho hS.1 hT.2.1 hT.1 hxS hxT
    intro y hy
    by_contra hyS
    refine hT.2.2 _ ?_ h1
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun H => hyS ?_⟩
    rw [← H] at hy
    exact (Finset.mem_filter.1 hy).2
  exact Finset.Subset.antisymm (key hT hS hxT hxS) (key hS hT hxS hxT)

lemma exists_min (T : Finset P) : T ⊆ Z → Supp u T → ∃ S ∈ mins u Z, S ⊆ T := by
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTZ hT
    by_cases h : ∃ T', T' ⊂ T ∧ Supp u T'
    · obtain ⟨T', h1, h2⟩ := h
      obtain ⟨S, hS, hST⟩ := ih T' h1 (h1.1.trans hTZ) h2
      exact ⟨S, hS, hST.trans h1.1⟩
    · exact ⟨T, mem_mins.2 ⟨hTZ, hT, fun T' h1 h2 => h ⟨T', h1, h2⟩⟩, Finset.Subset.refl _⟩

lemma supp_pos (ho : Obtuse u Z) (f : P → ℝ) (h0 : ∑ x ∈ Z, f x • u x = 0) {a : P} (ha : a ∈ Z)
    (hfa : 0 < f a) : Supp u (Z.filter fun x => 0 < f x) := by
  refine ⟨⟨a, Finset.mem_filter.2 ⟨ha, hfa⟩⟩, f, fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Z fun x => 0 < f x] at h0
  have h1 : 0 ≤ inner ℝ (∑ x ∈ Z.filter (fun x => 0 < f x), f x • u x)
      (∑ x ∈ Z.filter (fun x => ¬ 0 < f x), f x • u x) := by
    rw [sum_inner]
    refine Finset.sum_nonneg fun x hx => ?_
    rw [inner_sum]
    refine Finset.sum_nonneg fun y hy => ?_
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    have hxy : x ≠ y := fun H => hy'.2 (H ▸ hx'.2)
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg hx'.2.le
      (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hy'.2) (ho x hx'.1 y hy'.1 hxy))
  rw [eq_neg_of_add_eq_zero_right h0, inner_neg_right] at h1
  have h2 := real_inner_self_nonneg (x := ∑ x ∈ Z.filter (fun x => 0 < f x), f x • u x)
  exact inner_self_eq_zero.1 (le_antisymm (by linarith) h2)

/-- A nonzero dependence contains a minimal support on which it does not vanish. -/
lemma exists_min_of_dep (ho : Obtuse u Z) (f : P → ℝ) (h0 : ∑ x ∈ Z, f x • u x = 0) {a : P}
    (ha : a ∈ Z) (hfa : f a ≠ 0) : ∃ S ∈ mins u Z, ∀ x ∈ S, f x ≠ 0 := by
  rcases lt_or_gt_of_ne hfa with h | h
  · have h1 := supp_pos ho (fun x => - f x)
      (by simp only [neg_smul, Finset.sum_neg_distrib, h0, neg_zero]) ha (by simpa using h)
    obtain ⟨S, hS, hST⟩ := exists_min _ (Finset.filter_subset _ _) h1
    exact ⟨S, hS, fun x hx H => by
      have := (Finset.mem_filter.1 (hST hx)).2
      simp [H] at this⟩
  · have h1 := supp_pos ho f h0 ha h
    obtain ⟨S, hS, hST⟩ := exists_min _ (Finset.filter_subset _ _) h1
    exact ⟨S, hS, fun x hx => ((Finset.mem_filter.1 (hST hx)).2).ne'⟩

/-- There are at least `|Z| - dim E` minimal supports. -/
theorem card_le_mins [FiniteDimensional ℝ E] (ho : Obtuse u Z) :
    Z.card ≤ Module.finrank ℝ E + (mins u Z).card := by
  classical
  have hne : ∀ S : mins u Z, ∃ x, x ∈ (S : Finset P) := fun S => (mem_mins.1 S.2).2.1.1
  choose r hr using hne
  have hrZ : ∀ S, r S ∈ Z := fun S => (mem_mins.1 S.2).1 (hr S)
  let Φ : (Z → ℝ) →ₗ[ℝ] E × (mins u Z → ℝ) :=
    { toFun := fun f => (∑ x : Z, f x • u x, fun S => f ⟨r S, hrZ S⟩)
      map_add' := fun f g => by
        refine Prod.ext ?_ rfl
        show ∑ x : Z, (f x + g x) • u x = ∑ x : Z, f x • u x + ∑ x : Z, g x • u x
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => add_smul _ _ _
      map_smul' := fun c f => by
        refine Prod.ext ?_ rfl
        show ∑ x : Z, (c * f x) • u x = c • ∑ x : Z, f x • u x
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_smul _ _ _ }
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun f hf => ?_
    have h1 : ∑ x : Z, f x • u x = 0 := congrArg Prod.fst hf
    have h2 : ∀ S, f ⟨r S, hrZ S⟩ = 0 := fun S => congrFun (congrArg Prod.snd hf) S
    by_contra hne
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    obtain ⟨g, hg⟩ : ∃ g : P → ℝ, ∀ x : Z, g x = f x :=
      ⟨fun x => if h : x ∈ Z then f ⟨x, h⟩ else 0, fun x => by simp⟩
    have h3 : ∑ x ∈ Z, g x • u x = 0 := by
      rw [← Finset.sum_coe_sort Z, ← h1]
      exact Finset.sum_congr rfl fun x _ => by rw [hg]
    obtain ⟨S, hS, hSf⟩ := exists_min_of_dep ho g h3 a.2 (by rw [hg]; exact ha)
    exact hSf _ (hr ⟨S, hS⟩) ((hg ⟨r ⟨S, hS⟩, hrZ ⟨S, hS⟩⟩).trans (h2 ⟨S, hS⟩))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

/-- In a minimal support of nonzero vectors, every vertex has a noncontact inside the support. -/
lemma exists_neg (ho : Obtuse u Z) {S : Finset P} (hS : S ∈ mins u Z) (hu : ∀ x ∈ Z, u x ≠ 0)
    {x : P} (hx : x ∈ S) : ∃ y ∈ S, y ≠ x ∧ inner ℝ (u x) (u y) ≠ 0 := by
  have hS := mem_mins.1 hS
  obtain ⟨_, w, hw, h0⟩ := hS.2.1
  by_contra hc
  have hc' : ∀ y ∈ S, y ≠ x → inner ℝ (u x) (u y) = 0 := fun y hy hyx => by
    by_contra H; exact hc ⟨y, hy, hyx, H⟩
  have h1 : inner ℝ (u x) (∑ y ∈ S, w y • u y) = 0 := by rw [h0, inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single x
    (fun y hy hyx => by rw [real_inner_smul_right, hc' y hy hyx, mul_zero])
    (fun h => absurd hx h), real_inner_smul_right] at h1
  exact hu x (hS.1 hx) (inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hw x hx).ne'))

lemma two_le_card (ho : Obtuse u Z) {S : Finset P} (hS : S ∈ mins u Z) (hu : ∀ x ∈ Z, u x ≠ 0) :
    2 ≤ S.card := by
  obtain ⟨x, hx⟩ := (mem_mins.1 hS).2.1.1
  obtain ⟨y, hy, hyx, _⟩ := exists_neg ho hS hu hx
  exact Finset.one_lt_card.2 ⟨y, hy, x, hx, hyx⟩

lemma sum_card_le (ho : Obtuse u Z) : ∑ S ∈ mins u Z, S.card ≤ Z.card := by
  have h : ((mins u Z).biUnion fun S => S).card = ∑ S ∈ mins u Z, S.card :=
    Finset.card_biUnion fun S hS T hT hne => Finset.disjoint_left.2 fun x hxS hxT =>
      hne (mins_eq ho hS hT hxS hxT)
  rw [← h]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun S hS => (mem_mins.1 hS).1)

end Obtuse

/-! ### The noncontact graph -/

variable {P : Type*} [Fintype P] [DecidableEq P] {d : ℕ}

/-- The noncontact graph `H`: distinct points whose distance is not one. -/
def graph (X : P → EuclideanSpace ℝ (Fin d)) : SimpleGraph P :=
  SimpleGraph.fromRel fun x y => ‖X x - X y‖ ≠ 1

/-- The number of noncontacts (unordered pairs of distinct points at distance other than one). -/
noncomputable def numNoncontacts (X : P → EuclideanSpace ℝ (Fin d)) : ℕ := (graph X).edgeSet.ncard

lemma graph_adj (X : P → EuclideanSpace ℝ (Fin d)) (x y : P) :
    (graph X).Adj x y ↔ x ≠ y ∧ ‖X x - X y‖ ≠ 1 := by
  unfold graph
  rw [SimpleGraph.fromRel_adj, norm_sub_rev (X y) (X x), or_self]

lemma noncontact_ne_zero (X : P → EuclideanSpace ℝ (Fin d)) (x y : P) :
    noncontact X x y ≠ 0 ↔ (graph X).Adj x y := by
  rw [graph_adj]
  by_cases hxy : x = y
  · subst hxy; simp [noncontact]
  · have h1 : noncontact X x y = ‖X x - X y‖ ^ 2 - 1 := by simp only [noncontact, if_neg hxy]
    rw [h1, sub_ne_zero]
    have h2 : ‖X x - X y‖ ^ 2 = 1 ↔ ‖X x - X y‖ = 1 :=
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
    rw [Ne, h2]
    exact ⟨fun h => ⟨hxy, h⟩, fun h => h.2⟩

lemma mem_nb (X : P → EuclideanSpace ℝ (Fin d)) (x : P) :
    ∃ nb : Finset P, (∀ y, y ∈ nb ↔ (graph X).Adj x y) ∧ nb.card = deg (noncontact X) x := by
  classical
  refine ⟨univ.filter fun y => noncontact X x y ≠ 0, fun y => ?_, ?_⟩
  · rw [Finset.mem_filter, ← noncontact_ne_zero]
    exact and_iff_right (Finset.mem_univ y)
  · unfold deg
    congr!

/-- Handshake. -/
lemma sum_deg (X : P → EuclideanSpace ℝ (Fin d)) :
    ∑ x, deg (noncontact X) x = 2 * numNoncontacts X := by
  classical
  have h := (graph X).sum_degrees_eq_twice_card_edges
  have h1 : numNoncontacts X = (graph X).edgeFinset.card := by
    unfold numNoncontacts
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨nb, hnb, hc⟩ := mem_nb X x
  rw [← hc, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [hnb, SimpleGraph.mem_neighborFinset]

/-- The points at squared distance one half from `c`. -/
noncomputable def sphere (X : P → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    Finset P := by
  classical exact univ.filter fun x => ‖X x - c‖ ^ 2 = 1 / 2

lemma mem_sphere (X : P → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) (x : P) :
    x ∈ sphere X c ↔ ‖X x - c‖ ^ 2 = 1 / 2 := by
  unfold sphere
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

lemma inner_sphere {X : P → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d)} {x y : P}
    (hx : x ∈ sphere X c) (hy : y ∈ sphere X c) :
    2 * inner ℝ (X x - c) (X y - c) = 1 - ‖X x - X y‖ ^ 2 := by
  have h := norm_sub_sq_real (X x - c) (X y - c)
  rw [sub_sub_sub_cancel_right, (mem_sphere X c x).1 hx, (mem_sphere X c y).1 hy] at h
  linarith

lemma inner_eq_zero_iff {X : P → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d)} {x y : P}
    (hx : x ∈ sphere X c) (hy : y ∈ sphere X c) (hxy : x ≠ y) :
    inner ℝ (X x - c) (X y - c) = 0 ↔ ¬ (graph X).Adj x y := by
  have h := inner_sphere hx hy
  rw [graph_adj, not_and, not_not]
  constructor
  · intro h0 _
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [h0] at h; linarith)
  · intro h1
    rw [h1 hxy] at h
    linarith

/-- Everything Section 5 derives about the sphere, before any size estimate. -/
theorem sphere_counts (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (c : EuclideanSpace ℝ (Fin d)) :
    ∃ M : Finset (Finset P),
      (sphere X c).card ≤ d + M.card ∧
      (∀ S ∈ M, S ⊆ sphere X c) ∧ (∀ S ∈ M, 2 ≤ S.card) ∧
      (∑ S ∈ M, S.card ≤ (sphere X c).card) ∧
      (∀ S ∈ M, ∀ T ∈ M, ∀ x, x ∈ S → x ∈ T → S = T) ∧
      (∀ S ∈ M, ∀ x ∈ S, ∀ z ∈ sphere X c, z ∉ S → ¬ (graph X).Adj x z) ∧
      (∀ S ∈ M, ∃ x ∈ S, ∃ y ∈ S, (graph X).Adj x y) ∧
      (∀ S ∈ M, ∀ z, z ∉ sphere X c → ∃ x ∈ S, (graph X).Adj z x) ∧
      (∀ S ∈ M, S.card = 2 → ∀ x ∈ S, ∀ y ∈ S, x ≠ y → X y - c = -(X x - c)) := by
  obtain ⟨u, hu⟩ : ∃ u : P → EuclideanSpace ℝ (Fin d), ∀ x, u x = X x - c := ⟨_, fun _ => rfl⟩
  have ho : Obtuse u (sphere X c) := fun x hx y hy hxy => by
    have h1 := inner_sphere hx hy
    have h2 := one_le_pow₀ (hsep x y hxy) (n := 2)
    rw [hu, hu]
    linarith
  have hn : ∀ x ∈ sphere X c, ‖u x‖ ^ 2 = 1 / 2 := fun x hx => by
    rw [hu]; exact (mem_sphere X c x).1 hx
  have hne : ∀ x ∈ sphere X c, u x ≠ 0 := fun x hx H => by
    have := hn x hx
    rw [H, norm_zero] at this
    norm_num at this
  refine ⟨mins u (sphere X c), ?_, fun S hS => (mem_mins.1 hS).1,
    fun S hS => two_le_card ho hS hne, sum_card_le ho,
    fun S hS T hT x hxS hxT => mins_eq ho hS hT hxS hxT, ?_, ?_, ?_, ?_⟩
  · have h := card_le_mins ho
    rwa [finrank_euclideanSpace_fin] at h
  · intro S hS x hx z hz hzS
    have hS' := mem_mins.1 hS
    have h := hS'.2.1.orth ho hS'.1 hz hzS x hx
    rw [hu, hu] at h
    exact (inner_eq_zero_iff (hS'.1 hx) hz fun H => hzS (H ▸ hx)).1 h
  · intro S hS
    have hS' := mem_mins.1 hS
    obtain ⟨x, hx⟩ := hS'.2.1.1
    obtain ⟨y, hy, hyx, h⟩ := exists_neg ho hS hne hx
    refine ⟨x, hx, y, hy, ?_⟩
    by_contra hadj
    rw [hu, hu] at h
    exact h ((inner_eq_zero_iff (hS'.1 hx) (hS'.1 hy) (Ne.symm hyx)).2 hadj)
  · intro S hS z hz
    have hS' := mem_mins.1 hS
    obtain ⟨⟨a, ha⟩, w, hw, h0⟩ := hS'.2.1
    by_contra hc
    have h1 : ∀ x ∈ S, ‖X z - X x‖ = 1 := fun x hx => by
      by_contra h
      exact hc ⟨x, hx, (graph_adj X z x).2 ⟨fun H => hz (H ▸ hS'.1 hx), h⟩⟩
    have h2 : ∀ x ∈ S, w x * (1 / 2 - ‖X z - c‖ ^ 2) = -2 * (w x * inner ℝ (X z - c) (u x)) := by
      intro x hx
      have h := norm_sub_sq_real (X z - c) (X x - c)
      rw [sub_sub_sub_cancel_right, h1 x hx, (mem_sphere X c x).1 (hS'.1 hx)] at h
      rw [hu]
      linear_combination (w x) * h
    have h3 : (∑ x ∈ S, w x) * (1 / 2 - ‖X z - c‖ ^ 2) = 0 := by
      rw [Finset.sum_mul, Finset.sum_congr rfl h2, ← Finset.mul_sum]
      have : ∑ x ∈ S, w x * inner ℝ (X z - c) (u x) = inner ℝ (X z - c) (∑ x ∈ S, w x • u x) := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun x _ => (real_inner_smul_right _ _ _).symm
      rw [this, h0, inner_zero_right, mul_zero]
    have h4 : 0 < ∑ x ∈ S, w x := Finset.sum_pos hw ⟨a, ha⟩
    have h5 := (mul_eq_zero.1 h3).resolve_left h4.ne'
    exact hz ((mem_sphere X c z).2 (by linarith))
  · intro S hS hS2 x hx y hy hxy
    have hS' := mem_mins.1 hS
    obtain ⟨_, w, hw, h0⟩ := hS'.2.1
    have hSe : S = {x, y} := (Finset.eq_of_subset_of_card_le
      (by intro t ht; rcases Finset.mem_insert.1 ht with h | h
          · rw [h]; exact hx
          · rw [Finset.mem_singleton.1 h]; exact hy)
      (by rw [hS2, Finset.card_pair hxy])).symm
    rw [hSe, Finset.sum_pair hxy] at h0
    have wx := hw x hx
    have wy := hw y hy
    have h1 : w x • u x = -(w y • u y) := eq_neg_of_add_eq_zero_left h0
    have h2 : w x ^ 2 * (1 / 2) = w y ^ 2 * (1 / 2) := by
      have := congrArg (fun t => ‖t‖ ^ 2) h1
      simp only [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
      rwa [hn x (hS'.1 hx), hn y (hS'.1 hy)] at this
    have h3 : w x = w y := by
      have : w x ^ 2 = w y ^ 2 := by linarith
      exact (pow_left_inj₀ wx.le wy.le two_ne_zero).1 this
    rw [← h3, ← smul_neg] at h1
    have h4 : u x = -u y := smul_right_injective _ wx.ne' h1
    rw [← hu, ← hu, h4, neg_neg]

/-- **Theorem B.** `c` is the centre of the sphere of radius `1/√2`, `i` the number of points off it. The family `e`
lists the mutually orthogonal antipodal pairs on the sphere. -/
theorem theoremB {s j : ℕ} (hj : 4 ≤ j) (hsj : j + 1 ≤ s) (hd : 4096 * s ^ 2 ≤ d)
    (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hcard : Fintype.card P = 2 * d + j) (hm : numNoncontacts X ≤ s * d) :
    ∃ (c : EuclideanSpace ℝ (Fin d)) (i : ℕ),
      ((sphere X c)ᶜ).card = i ∧ j ≤ i ∧ i ≤ s - 1 ∧
      (i + 1) * (d + j - i) ≤ numNoncontacts X ∧
      (∃ (Q : ℕ) (e : Fin Q × Bool → P), d - 2 * (i - j) ≤ Q ∧ Function.Injective e ∧
        (∀ p, e p ∈ sphere X c) ∧
        (∀ a, X (e (a, true)) - c = -(X (e (a, false)) - c)) ∧
        (∀ a b, a ≠ b → inner ℝ (X (e (a, false)) - c) (X (e (b, false)) - c) = 0)) ∧
      (∀ x, x ∈ sphere X c ↔ (deg (noncontact X) x : ℝ) < (d : ℝ) / 2) := by
  classical
  obtain ⟨x, y, hxy, hdx, hdy, hxy2⟩ :=
    ContactSection2.exists_exact_pair hj hsj hd X hsep hcard (by rw [sum_deg]; omega)
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin d), c = (1 / 2 : ℝ) • (X x + X y) := ⟨_, rfl⟩
  -- squared distance to the midpoint
  have hmid : ∀ z, ‖X z - c‖ ^ 2 = (‖X z - X x‖ ^ 2 + ‖X z - X y‖ ^ 2) / 2 - 1 / 2 := by
    intro z
    have e1 : X z - c = (1 / 2 : ℝ) • ((X z - X x) + (X z - X y)) := by
      rw [hc]; module
    have e2 : X x - X y = (X z - X y) - (X z - X x) := by abel
    have h1 := norm_add_sq_real (X z - X x) (X z - X y)
    have h2 := norm_sub_sq_real (X z - X y) (X z - X x)
    rw [← e2, hxy2, real_inner_comm] at h2
    rw [e1, norm_smul, mul_pow, h1]
    norm_num
    linarith
  obtain ⟨nx, hnx, hnxc⟩ := mem_nb X x
  obtain ⟨ny, hny, hnyc⟩ := mem_nb X y
  have hxZ : x ∈ sphere X c := by
    rw [mem_sphere, hmid, sub_self, norm_zero, hxy2]; norm_num
  have hyZ : y ∈ sphere X c := by
    rw [mem_sphere, hmid, sub_self, norm_zero, norm_sub_rev, hxy2]; norm_num
  have hsub : (sphere X c)ᶜ ⊆ nx ∪ ny := by
    intro z hz
    have hz := Finset.mem_compl.1 hz
    by_contra hzn
    rw [Finset.mem_union, hnx, hny, graph_adj, graph_adj] at hzn
    have hzx : x ≠ z := fun H => hz (H ▸ hxZ)
    have hzy : y ≠ z := fun H => hz (H ▸ hyZ)
    have h1 : ‖X z - X x‖ = 1 := by
      rw [norm_sub_rev]; by_contra h; exact hzn (Or.inl ⟨hzx, h⟩)
    have h2 : ‖X z - X y‖ = 1 := by
      rw [norm_sub_rev]; by_contra h; exact hzn (Or.inr ⟨hzy, h⟩)
    apply hz
    rw [mem_sphere, hmid, h1, h2]; norm_num
  obtain ⟨i, hi⟩ : ∃ i, i = ((sphere X c)ᶜ).card := ⟨_, rfl⟩
  have hi1 : (i : ℝ) + 2 ≤ Real.sqrt d := by
    have h1 : i ≤ deg (noncontact X) x + deg (noncontact X) y := by
      rw [hi, ← hnxc, ← hnyc]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (i : ℝ) ≤ deg (noncontact X) x + deg (noncontact X) y := by exact_mod_cast h1
    linarith
  have hi2 : (i + 2) * (i + 2) ≤ d := by
    have h1 := mul_self_le_mul_self (by positivity) hi1
    rw [Real.mul_self_sqrt (Nat.cast_nonneg d)] at h1
    exact_mod_cast h1
  have hZc : (sphere X c).card + i = 2 * d + j := by
    rw [hi, Finset.card_add_card_compl, hcard]
  obtain ⟨M, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := sphere_counts X hsep c
  have hid : i < d := by nlinarith
  have hMa : d + j - i ≤ M.card := by omega
  have h2M : 2 * M.card ≤ (sphere X c).card := by
    have h1 := Finset.card_nsmul_le_sum M (fun S => S.card) 2 m3
    rw [smul_eq_mul] at h1
    omega
  have hji : j ≤ i := by omega
  -- counting noncontacts
  have hcount : (i + 1) * M.card ≤ numNoncontacts X := by
    haveI : Nonempty P := ⟨x⟩
    choose! a ha b hb hab using m7
    choose! g hg hgadj using m8
    have h1 : numNoncontacts X = (graph X).edgeFinset.card := by
      unfold numNoncontacts
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h2 : Fintype.card (Option ((sphere X c)ᶜ : Finset P) × M) = (i + 1) * M.card := by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_coe, Fintype.card_coe, hi]
    rw [h1, ← h2, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => match p with
      | (none, S) => s(a S, b S)
      | (some z, S) => s((z : P), g S z)) ?_ ?_
    · rintro ⟨_ | z, S⟩ _
      · exact Finset.mem_coe.2 (SimpleGraph.mem_edgeFinset.2 (hab S S.2))
      · exact Finset.mem_coe.2
          (SimpleGraph.mem_edgeFinset.2 (hgadj S S.2 z (Finset.mem_compl.1 z.2)))
    · rintro ⟨_ | z, S⟩ _ ⟨_ | z', T⟩ _ hST
      · have h : s(a S, b S) = s(a T, b T) := hST
        have hS : a S ∈ (T : Finset P) := by
          rcases Sym2.eq_iff.1 h with h | h
          · rw [h.1]; exact ha T T.2
          · rw [h.1]; exact hb T T.2
        rw [Subtype.ext (m5 S S.2 T T.2 _ (ha S S.2) hS)]
      · have h : s(a S, b S) = s((z' : P), g T z') := hST
        exfalso
        apply Finset.mem_compl.1 z'.2
        rcases Sym2.eq_iff.1 h with h | h
        · rw [← h.1]; exact m2 S S.2 (ha S S.2)
        · rw [← h.2]; exact m2 S S.2 (hb S S.2)
      · have h : s((z : P), g S z) = s(a T, b T) := hST
        exfalso
        apply Finset.mem_compl.1 z.2
        rcases Sym2.eq_iff.1 h with h | h
        · rw [h.1]; exact m2 T T.2 (ha T T.2)
        · rw [h.1]; exact m2 T T.2 (hb T T.2)
      · have h : s((z : P), g S z) = s((z' : P), g T z') := hST
        have hz := Finset.mem_compl.1 z.2
        have hz' := Finset.mem_compl.1 z'.2
        rcases Sym2.eq_iff.1 h with h | h
        · have hS : g S z ∈ (T : Finset P) := by rw [h.2]; exact hg T T.2 z' hz'
          rw [Subtype.ext (m5 S S.2 T T.2 _ (hg S S.2 z hz) hS), Subtype.ext h.1]
        · exact absurd (by rw [h.1]; exact m2 T T.2 (hg T T.2 z' hz')) hz
  have hlow : (i + 1) * (d + j - i) ≤ numNoncontacts X :=
    (Nat.mul_le_mul_left _ hMa).trans hcount
  have his : i ≤ s - 1 := by
    by_contra hcon
    have hsi : s ≤ i := by omega
    obtain ⟨t, ht⟩ : ∃ t, d + j - i = t := ⟨_, rfl⟩
    rw [ht] at hlow
    have ht' : t + i = d + j := by omega
    have h1 := hlow.trans hm
    have h2 : s * d ≤ i * d := Nat.mul_le_mul_right _ hsi
    nlinarith
  refine ⟨c, i, hi.symm, hji, his, hlow, ?_, ?_⟩
  · -- the antipodal pairs
    obtain ⟨M2, hM2⟩ : ∃ M2 : Finset (Finset P), M2 = M.filter fun S => S.card = 2 := ⟨_, rfl⟩
    have mM2 : ∀ S, S ∈ M2 ↔ S ∈ M ∧ S.card = 2 := fun S => by rw [hM2, Finset.mem_filter]
    have hM2c : 3 * M.card ≤ (sphere X c).card + M2.card := by
      have h1 : ∑ S ∈ M, 3 ≤ ∑ S ∈ M, (S.card + if S.card = 2 then 1 else 0) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have := m3 S hS
        split_ifs <;> omega
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.card_filter, ← hM2] at h1
      omega
    have hpair : ∀ S : M2, ∃ p : P × P, p.1 ∈ (S : Finset P) ∧ p.2 ∈ (S : Finset P) ∧ p.1 ≠ p.2 := by
      intro S
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 ((mM2 S).1 S.2).2
      exact ⟨(a, b), by rw [he]; simp, by rw [he]; simp, hab⟩
    choose p hp1 hp2 hp3 using hpair
    let t := M2.equivFin.symm
    have hM : ∀ a, (t a : Finset P) ∈ M := fun a => ((mM2 _).1 (t a).2).1
    have hmem : ∀ q : Fin M2.card × Bool, (cond q.2 (p (t q.1)).2 (p (t q.1)).1) ∈
        (t q.1 : Finset P) := by
      rintro ⟨a, b⟩
      cases b
      · exact hp1 _
      · exact hp2 _
    refine ⟨M2.card, fun q => cond q.2 (p (t q.1)).2 (p (t q.1)).1, by omega, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h1 := hmem (a, b)
      have h2 := hmem (a', b')
      have h' : (cond b (p (t a)).2 (p (t a)).1) = cond b' (p (t a')).2 (p (t a')).1 := h
      have h3 : (t a : Finset P) = t a' := m5 _ (hM a) _ (hM a') _ h1 (by
        show (cond b (p (t a)).2 (p (t a)).1) ∈ _
        rw [h']; exact h2)
      have h4 : a = a' := t.injective (Subtype.ext h3)
      subst h4
      cases b <;> cases b'
      · rfl
      · exact absurd h' (hp3 _)
      · exact absurd h'.symm (hp3 _)
      · rfl
    · exact fun q => m2 _ (hM q.1) (hmem q)
    · exact fun a => m9 _ (hM a) ((mM2 _).1 (t a).2).2 _ (hp1 _) _ (hp2 _) (hp3 _)
    · intro a b hab
      have h1 : (p (t b)).1 ∉ (t a : Finset P) := fun H =>
        hab (t.injective (Subtype.ext (m5 _ (hM a) _ (hM b) _ H (hp1 _))))
      have hbZ := m2 _ (hM b) (hp1 (t b))
      exact (inner_eq_zero_iff (m2 _ (hM a) (hp1 (t a))) hbZ fun H => h1 (H ▸ hp1 (t a))).2
        (m6 _ (hM a) _ (hp1 (t a)) _ hbZ h1)
  · -- degrees characterise the sphere
    have hs5 : 5 ≤ s := by omega
    have hbig : 8 * i + 8 ≤ d := by nlinarith
    intro z
    obtain ⟨nz, hnz, hnzc⟩ := mem_nb X z
    constructor
    · intro hz
      have hW : ∃ C : Finset P, z ∈ C ∧ C ⊆ sphere X c ∧
          (∀ w ∈ sphere X c, (graph X).Adj z w → w ∈ C) ∧
          C.card + 2 * M.card ≤ (sphere X c).card + 2 := by
        by_cases hzM : ∃ S ∈ M, z ∈ S
        · obtain ⟨S, hS, hzS⟩ := hzM
          refine ⟨S, hzS, m2 S hS, fun w hw hadj => ?_, ?_⟩
          · by_contra hwS
            exact m6 S hS z hzS w hw hwS hadj
          · have h1 := Finset.add_sum_erase M (fun S => S.card) hS
            have h2 := Finset.card_nsmul_le_sum (M.erase S) (fun S => S.card) 2
              fun T hT => m3 T (Finset.mem_of_mem_erase hT)
            rw [smul_eq_mul, Finset.card_erase_of_mem hS] at h2
            have h1' : S.card + ∑ T ∈ M.erase S, T.card = ∑ T ∈ M, T.card := h1
            have := Finset.card_pos.2 ⟨S, hS⟩
            omega
        · refine ⟨sphere X c \ M.biUnion fun S => S, ?_, Finset.sdiff_subset, ?_, ?_⟩
          · refine Finset.mem_sdiff.2 ⟨hz, fun H => ?_⟩
            obtain ⟨S, hS, hzS⟩ := Finset.mem_biUnion.1 H
            exact hzM ⟨S, hS, hzS⟩
          · intro w hw hadj
            refine Finset.mem_sdiff.2 ⟨hw, fun H => ?_⟩
            obtain ⟨S, hS, hwS⟩ := Finset.mem_biUnion.1 H
            exact m6 S hS w hwS z hz (fun h => hzM ⟨S, hS, h⟩) hadj.symm
          · have h0 : (M.biUnion fun S => S) ⊆ sphere X c :=
              Finset.biUnion_subset.2 fun S hS => m2 S hS
            have h1 := Finset.card_sdiff_add_card_eq_card h0
            have h2 : (M.biUnion fun S => S).card = ∑ S ∈ M, S.card :=
              Finset.card_biUnion fun S hS T hT hne => Finset.disjoint_left.2 fun x hxS hxT =>
                hne (m5 S hS T hT x hxS hxT)
            have h3 := Finset.card_nsmul_le_sum M (fun S => S.card) 2 m3
            rw [smul_eq_mul] at h3
            omega
      obtain ⟨C, hzC, _, hC2, hC3⟩ := hW
      have h1 : nz ⊆ C.erase z ∪ (sphere X c)ᶜ := by
        intro w hw
        have hadj := (hnz w).1 hw
        by_cases hwZ : w ∈ sphere X c
        · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hadj.ne', hC2 w hwZ hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.2 hwZ)
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rw [Finset.card_erase_of_mem hzC, ← hi, hnzc] at h2
      have h3 : 2 * deg (noncontact X) z < d := by omega
      have h4 : 2 * (deg (noncontact X) z : ℝ) < d := by exact_mod_cast h3
      linarith
    · intro hlt
      by_contra hz
      have h1 : M.card ≤ nz.card := by
        choose! g hg hgadj using m8
        refine Finset.card_le_card_of_injOn (fun S => g S z) ?_ ?_
        · intro S hS
          exact Finset.mem_coe.2 ((hnz _).2 (hgadj S (Finset.mem_coe.1 hS) z hz))
        · intro S hS T hT hST
          have hST : g S z = g T z := hST
          exact m5 S hS T hT _ (hg S hS z hz) (by rw [hST]; exact hg T hT z hz)
      have h2 : d < 2 * deg (noncontact X) z := by omega
      have h3 : (d : ℝ) < 2 * (deg (noncontact X) z : ℝ) := by exact_mod_cast h2
      linarith

/-- **Theorem B, last sentence.** With `s = j + 2` and fewer than `(j + 2)(d - 1)` noncontacts, exactly `j` points lie off
the sphere, and the points on it are `d` mutually orthogonal antipodal pairs: a regular cross-polytope. -/
theorem theoremB_cross_polytope {j : ℕ} (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d)
    (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hcard : Fintype.card P = 2 * d + j) (hm : numNoncontacts X < (j + 2) * (d - 1)) :
    ∃ (c : EuclideanSpace ℝ (Fin d)) (e : Fin d × Bool → P),
      ((sphere X c)ᶜ).card = j ∧ Function.Injective e ∧
      (∀ x, x ∈ sphere X c ↔ ∃ p, e p = x) ∧
      (∀ a, X (e (a, true)) - c = -(X (e (a, false)) - c)) ∧
      (∀ a b, a ≠ b → inner ℝ (X (e (a, false)) - c) (X (e (b, false)) - c) = 0) := by
  classical
  have hm' : numNoncontacts X ≤ (j + 2) * d :=
    hm.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le d 1))
  obtain ⟨c, i, hi, hji, his, hlow, ⟨Q, e, hQ, he, heZ, hanti, horth⟩, _⟩ :=
    theoremB hj (by omega) hd X hsep hcard hm'
  have hij : i = j := by
    by_contra hne
    have h1 : i = j + 1 := by omega
    rw [h1] at hlow
    have h2 : d + j - (j + 1) = d - 1 := by omega
    rw [h2] at hlow
    exact absurd hlow (not_le.2 hm)
  rw [hij] at hi hQ
  have hQ' : d ≤ Q := by omega
  have hZ : (sphere X c).card = 2 * d := by
    have := Finset.card_add_card_compl (sphere X c)
    omega
  obtain ⟨e', he'⟩ : ∃ e' : Fin d × Bool → P, ∀ q, e' q = e (Fin.castLE hQ' q.1, q.2) :=
    ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective e' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rw [he', he'] at h
    have h1 := he h
    have h2 := congrArg Prod.fst h1
    have h3 : b = b' := congrArg Prod.snd h1
    have h4 : a = a' := Fin.castLE_injective hQ' h2
    rw [h3, h4]
  have himg : univ.image e' = sphere X c := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hx
      rw [he']; exact heZ _
    · rw [Finset.card_image_of_injective _ hinj, hZ, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, mul_comm]
  refine ⟨c, e', hi, hinj, fun x => ?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [← himg, Finset.mem_image]
    exact ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, Finset.mem_univ _, h⟩⟩
  · rw [he', he']; exact hanti _
  · rw [he', he']; exact horth _ _ fun H => hab (Fin.castLE_injective hQ' H)

end ContactSection5

#print axioms ContactSection5.sphere_counts
#print axioms ContactSection5.theoremB
#print axioms ContactSection5.theoremB_cross_polytope
