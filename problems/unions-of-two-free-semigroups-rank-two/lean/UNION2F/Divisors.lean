import UNION2F.Basic

/-! # Lemmas B, C, K and the divisor argument -/

namespace UNION2F

universe u
variable {S : Type u} [Semigroup S] {F G : Set S} {ℓ : S → ℕ}

/-- Hypothesis (N) of the paper: no `x y = x` or `y x = x` with `x`, `y` in different pieces. -/
def NoFix (F G : Set S) : Prop :=
  ∀ x ∈ F, ∀ y ∈ G, x * y ≠ x ∧ y * x ≠ x ∧ y * x ≠ y ∧ x * y ≠ y

lemma NoFix.swap (h : NoFix F G) : NoFix G F :=
  fun x hx y hy => ⟨(h y hy x hx).2.2.1, (h y hy x hx).2.2.2, (h y hy x hx).1, (h y hy x hx).2.1⟩

lemma NoFix.op (h : NoFix F G) :
    NoFix (MulOpposite.unop ⁻¹' F : Set Sᵐᵒᵖ) (MulOpposite.unop ⁻¹' G) := by
  intro x hx y hy
  obtain ⟨h1, h2, h3, h4⟩ := h _ hx _ hy
  exact ⟨fun e => h2 (congrArg MulOpposite.unop e), fun e => h1 (congrArg MulOpposite.unop e),
    fun e => h4 (congrArg MulOpposite.unop e), fun e => h3 (congrArg MulOpposite.unop e)⟩

lemma NoFix.right (h : Dec F G ℓ) (N : NoFix F G) (x : S) {t : S} (ht : t ∈ F) : x * t ≠ x := by
  intro e
  rcases h.cover x with hx | hx
  · have := h.F.len hx ht
    have := h.F.pos ht
    rw [e] at *; omega
  · exact (N t ht x hx).2.2.1 e

lemma NoFix.left (h : Dec F G ℓ) (N : NoFix F G) (x : S) {t : S} (ht : t ∈ F) : t * x ≠ x := by
  intro e
  rcases h.cover x with hx | hx
  · have := h.F.len ht hx
    have := h.F.pos ht
    rw [e] at *; omega
  · exact (N t ht x hx).2.2.2 e

/-- Counting over the cuts `w * v = z`. -/
lemma FreeLike.long {P : Set S} (hP : FreeLike P ℓ) (nr : ∀ x : S, ∀ t ∈ P, x * t ≠ x)
    (nl : ∀ x : S, ∀ t ∈ P, t * x ≠ x) {A : Set S} (hA : A.Finite) {z : S} (hz : z ∈ P) (p q : S)
    (H : ∀ w ∈ P, ∀ v ∈ P, w * v = z → p * w ∈ A ∨ v * q ∈ A) :
    ℓ z ≤ 2 * hA.toFinset.card + 1 := by
  classical
  have hs : ∀ i, ∃ w v, 0 < i → i < ℓ z → w ∈ P ∧ v ∈ P ∧ w * v = z ∧ ℓ w = i := by
    intro i
    by_cases h : 0 < i ∧ i < ℓ z
    · obtain ⟨y, hy, x, hx, e, hl⟩ := hP.split hz h.1 h.2
      exact ⟨y, x, fun _ _ => ⟨hy, hx, e, hl⟩⟩
    · exact ⟨z, z, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w v hwv using hs
  have hlt : ∀ i j, 0 < i → i < j → j < ℓ z → p * w i ≠ p * w j ∧ v i * q ≠ v j * q := by
    intro i j hi hij hj
    obtain ⟨wi, vi, ei, li⟩ := hwv i hi (by omega)
    obtain ⟨wj, vj, ej, lj⟩ := hwv j (by omega) hj
    obtain ⟨a, ha, b, hb, eab, la⟩ := hP.split (i := i) wj hi (by omega)
    have : a * (b * v j) = w i * v i := by rw [← mul_assoc, eab, ej, ei]
    obtain ⟨h1, h2⟩ := hP.levi ha (hP.mul hb vj) wi vi this (by omega)
    constructor
    · rw [← eab, h1, ← mul_assoc]; exact fun e => nr _ b hb e.symm
    · rw [← h2, mul_assoc]; exact nl _ b hb
  have inj : ∀ (f : ℕ → S), (∀ i j, 0 < i → i < j → j < ℓ z → f i ≠ f j) →
      ((Finset.Ioo 0 (ℓ z)).filter fun i => f i ∈ A).card ≤ hA.toFinset.card := by
    intro f hf
    refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi j hj e => ?_
    · simpa using (Finset.mem_filter.1 hi).2
    · have h1 := Finset.mem_Ioo.1 (Finset.mem_filter.1 hi).1
      have h2 := Finset.mem_Ioo.1 (Finset.mem_filter.1 hj).1
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (hf i j h1.1 h h2.2)
      · exact h
      · exact absurd e.symm (hf j i h2.1 h h1.2)
  have c1 := inj (fun i => p * w i) fun i j a b c => (hlt i j a b c).1
  have c2 := inj (fun i => v i * q) fun i j a b c => (hlt i j a b c).2
  have hsub : Finset.Ioo 0 (ℓ z) ⊆ ((Finset.Ioo 0 (ℓ z)).filter fun i => p * w i ∈ A) ∪
      ((Finset.Ioo 0 (ℓ z)).filter fun i => v i * q ∈ A) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hi
    obtain ⟨wi, vi, ei, -⟩ := hwv i h1 h2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact (H _ wi _ vi ei).imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩
  have c3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ioo] at c3
  omega

lemma lemmaC (h : Dec F G ℓ) (N : NoFix F G) {x r g : S} (hx : x ∈ F) (hr : r ∈ F) (_hg : g ∈ G)
    (e : x * g = r) (hl : ℓ r < ℓ x) : ∀ f ∈ F, g * f ∈ G := by
  intro f hf
  refine (h.cover _).resolve_left fun hgf => ?_
  obtain ⟨a, ha, b, hb, eab, la⟩ := h.F.split hx (h.F.pos hr) hl
  have h1 : a * (b * (g * f)) = r * f := by rw [← mul_assoc, eab, ← mul_assoc, e]
  obtain ⟨rfl, -⟩ := h.F.levi ha (h.F.mul hb hgf) hr hf h1 la
  have h2 : a * (b * g) = a := by rw [← mul_assoc, eab, e]
  rcases h.cover (b * g) with h3 | h3
  · exact N.right h a h3 h2
  · exact (N a ha _ h3).1 h2

lemma lemmaK (h : Dec F G ℓ) (N : NoFix F G) {y t : S} (_hy : y ∈ G) (ht : t ∈ G)
    (hyF : ∀ f ∈ F, y * f ∈ G) : ∃ M, ∀ z ∈ F, ∀ g ∈ G, z * g = t → ℓ z ≤ M := by
  refine ⟨_, fun z hz g hg e => h.F.long (fun x _ ht => N.right h x ht) (fun x _ ht => N.left h x ht)
    (h.G.fin (ℓ (y * t))) hz y y fun w hw v hv ewv => .inl ⟨hyF w hw, ?_⟩⟩
  have hvg : v * g ∈ G := by
    refine (h.cover _).resolve_left fun hc => h.disj (x := t) ?_ ht
    rw [← e, ← ewv, mul_assoc]; exact h.F.mul hw hc
  have := h.G.len (hyF w hw) hvg
  have e2 : y * w * (v * g) = y * t := by rw [← e, ← ewv]; simp only [mul_assoc]
  rw [e2] at this; omega

lemma lemmaB (h : Dec F G ℓ) (N : NoFix F G) {p r : S} (hp : p ∈ F) (hr : r ∈ F) :
    {g | g ∈ G ∧ p * g = r}.Finite := by
  by_contra hinf
  have big : ∀ n, ∃ g ∈ G, p * g = r ∧ n < ℓ g := by
    intro n
    by_contra hc
    push Not at hc
    exact hinf ((h.G.fin n).subset fun g hg => ⟨hg.1, hc g hg.1 hg.2⟩)
  have h1 : ∀ g' ∈ G, g' * p ∈ F := by
    intro g' hg'
    refine (h.cover _).resolve_right fun hc => ?_
    obtain ⟨g, hg, e, hl⟩ := big (ℓ (g' * r))
    have := h.G.len hc hg
    rw [mul_assoc, e] at this; omega
  obtain ⟨g, hg, e, hl⟩ := big (2 * (h.F.fin (ℓ r)).toFinset.card + 1)
  refine absurd (h.G.long (fun x _ ht => N.swap.right h.swap x ht) (fun x _ ht => N.swap.left h.swap x ht) (h.F.fin (ℓ r)) hg
    p p fun w hw v hv ewv => .inl ?_) (by omega)
  have hpw : p * w ∈ F := by
    refine (h.cover _).resolve_right fun hc => h.disj hr ?_
    rw [← e, ← ewv, ← mul_assoc]; exact h.G.mul hc hv
  refine ⟨hpw, not_lt.1 fun hlt => ?_⟩
  exact h.disj (h1 v hv)
    (lemmaC h N hpw hr hv (by rw [mul_assoc, ewv, e]) hlt p hp)

lemma lemmaB' (h : Dec F G ℓ) (N : NoFix F G) {g r : S} (hg : g ∈ G) (hr : r ∈ G) :
    {x | x ∈ F ∧ x * g = r}.Finite := by
  have := lemmaB h.swap.op N.swap.op (p := MulOpposite.op g) (r := MulOpposite.op r) hg hr
  refine (this.preimage (f := MulOpposite.op) MulOpposite.op_injective.injOn).subset ?_
  rintro x ⟨hx, e⟩
  exact ⟨hx, by rw [← MulOpposite.op_mul, e]⟩

omit [Semigroup S] in
lemma sup_bound {H : Set S} (hH : H.Finite) (Q : S → ℕ → Prop)
    (h : ∀ a ∈ H, ∃ M, ∀ n, Q a n → n ≤ M) : ∃ M, ∀ a ∈ H, ∀ n, Q a n → n ≤ M := by
  choose! f hf using h
  obtain ⟨M, hM⟩ := (hH.image f).bddAbove
  exact ⟨M, fun a ha n q => (hf a ha n q).trans (hM ⟨a, ha, rfl⟩)⟩

lemma boundF (h : Dec F G ℓ) (N : NoFix F G) {r : S} (hr : r ∈ F) :
    ∃ M, ∀ x ∈ F, ∀ g ∈ G, x * g = r → ℓ x ≤ M := by
  have hH : (⋃ p ∈ {p | p ∈ F ∧ ℓ p ≤ ℓ r}, {t | t ∈ G ∧ p * t = r}).Finite :=
    (h.F.fin _).biUnion fun p hp => lemmaB h N hp.1 hr
  obtain ⟨M, hM⟩ := sup_bound hH
    (fun t n => ∃ z ∈ F, ∃ g ∈ G, ∃ p ∈ F, z * g = t ∧ p * t = r ∧ ℓ p = ℓ r ∧ ℓ z = n) (by
      intro t ht
      simp only [Set.mem_iUnion] at ht
      obtain ⟨-, -, ht, -⟩ := ht
      by_contra hc
      push Not at hc
      obtain ⟨n, ⟨z, hz, g, hg, p, hp, e1, e2, hl, rfl⟩, -⟩ := hc 0
      have hgF := lemmaC h N (h.F.mul hp hz) hr hg (by rw [mul_assoc, e1, e2])
        (by have := h.F.len hp hz; have := h.F.pos hz; omega)
      obtain ⟨K, hK⟩ := lemmaK h N hg ht hgF
      obtain ⟨n, ⟨z', hz', g', hg', p', hp', e1', -, -, rfl⟩, hn⟩ := hc K
      have := hK z' hz' g' hg' e1'
      omega)
  refine ⟨ℓ r + M, fun x hx g hg e => ?_⟩
  by_contra hlt
  obtain ⟨p, hp, z, hz, e1, hl⟩ := h.F.split hx (h.F.pos hr) (by omega)
  have e2 : p * (z * g) = r := by rw [← mul_assoc, e1, e]
  have hzg : z * g ∈ G := by
    refine (h.cover _).resolve_left fun hc => ?_
    have := h.F.len hp hc
    have := h.F.pos hc
    rw [e2] at *; omega
  have := hM (z * g) (by
    simp only [Set.mem_iUnion]
    exact ⟨p, ⟨hp, hl.le⟩, hzg, e2⟩) (ℓ z) ⟨z, hz, g, hg, p, hp, rfl, e2, hl, rfl⟩
  have := h.F.len hp hz
  rw [e1] at this; omega

lemma boundG (h : Dec F G ℓ) (N : NoFix F G) {r : S} (hr : r ∈ G) :
    ∃ M, ∀ x ∈ F, ∀ g ∈ G, x * g = r → ℓ x ≤ M := by
  have hX : (⋃ d ∈ {d | d ∈ G ∧ ℓ d ≤ ℓ r}, {x | x ∈ F ∧ x * d = r}).Finite :=
    (h.G.fin _).biUnion fun d hd => lemmaB' h N hd.1 hr
  obtain ⟨M1, hM1⟩ := (hX.image ℓ).bddAbove
  obtain ⟨M, hM⟩ := sup_bound hX
    (fun t n => ∃ x ∈ F, ∃ c ∈ G, ∃ d ∈ G, x * c = t ∧ t * d = r ∧ ℓ x = n) (by
      intro t ht
      simp only [Set.mem_iUnion] at ht
      obtain ⟨-, -, ht, -⟩ := ht
      by_contra hc
      push Not at hc
      obtain ⟨n, ⟨x, hx, c, hcG, d, hd, e1, e2, rfl⟩, hn⟩ := hc (ℓ t)
      have hcF := lemmaC h N hx ht hcG e1 hn
      obtain ⟨K, hK⟩ := lemmaK h N hcG hr hcF
      obtain ⟨n, ⟨x', hx', c', hc', d', hd', e1', e2', rfl⟩, hn⟩ := hc K
      have := hK x' hx' _ (h.G.mul hc' hd') (by rw [← mul_assoc, e1', e2'])
      omega)
  refine ⟨max M1 M, fun x hx g hg e => ?_⟩
  by_cases hlg : ℓ g ≤ ℓ r
  · refine le_max_of_le_left (hM1 ⟨x, ?_, rfl⟩)
    simp only [Set.mem_iUnion]
    exact ⟨g, ⟨hg, hlg⟩, hx, e⟩
  · have := h.G.pos hr
    obtain ⟨c, hc, d, hd, e1, hl⟩ := h.G.split (i := ℓ g - ℓ r) hg (by omega) (by omega)
    have e2 : x * c * d = r := by rw [mul_assoc, e1, e]
    have hld : ℓ d = ℓ r := by have := h.G.len hc hd; rw [e1] at this; omega
    have hxc : x * c ∈ F := by
      refine (h.cover _).resolve_right fun hc' => ?_
      have := h.G.len hc' hd
      have := h.G.pos hc'
      rw [e2] at *; omega
    refine le_max_of_le_right (hM (x * c) ?_ _ ⟨x, hx, c, hc, d, hd, rfl, e2, rfl⟩)
    simp only [Set.mem_iUnion]
    exact ⟨d, ⟨hd, hld.le⟩, hxc, e2⟩

lemma bound (h : Dec F G ℓ) (N : NoFix F G) (r : S) :
    ∃ M, ∀ x ∈ F, ∀ g ∈ G, x * g = r → ℓ x ≤ M :=
  (h.cover r).elim (boundF h N) (boundG h N)

lemma boundMid (h : Dec F G ℓ) (N : NoFix F G) (r : S) :
    ∃ M, ∀ z ∈ F, ∀ p q : S, p * z * q = r → ℓ z ≤ M := by
  obtain ⟨M1, h1⟩ := bound h N r
  obtain ⟨M2, h2⟩ := bound h.op N.op (MulOpposite.op r)
  have h2' : ∀ x ∈ F, ∀ g ∈ G, g * x = r → ℓ x ≤ M2 := fun x hx g hg e =>
    h2 (MulOpposite.op x) hx (MulOpposite.op g) hg (by rw [← MulOpposite.op_mul, e])
  let m := max (ℓ r) (max M1 M2)
  have hA : {x | ℓ x ≤ m}.Finite := ((h.F.fin m).union (h.G.fin m)).subset fun x hx =>
    (h.cover x).imp (fun a => ⟨a, hx⟩) fun a => ⟨a, hx⟩
  refine ⟨_, fun z hz p q e => h.F.long (fun x _ ht => N.right h x ht) (fun x _ ht => N.left h x ht) hA hz p q
    fun w hw v hv ewv => ?_⟩
  have e' : p * w * (v * q) = r := by rw [← e, ← ewv]; simp only [mul_assoc]
  have l1 : ℓ r ≤ m := le_max_left _ _
  have l2 : M1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : M2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  rcases h.cover (p * w) with a | a <;> rcases h.cover (v * q) with b | b
  · left; have := h.F.len a b; rw [e'] at this; change ℓ _ ≤ m; omega
  · left; exact (h1 _ a _ b e').trans l2
  · right; exact (h2' _ b _ a e').trans l3
  · left; have := h.G.len a b; rw [e'] at this; change ℓ _ ≤ m; omega

/-- `x` divides `r`. -/
def Divides (x r : S) : Prop := ∃ p q : WithOne S, p * ↑x * q = ↑r

lemma divisors_fin_piece (h : Dec F G ℓ) (N : NoFix F G) (r : S) :
    {x | x ∈ F ∧ Divides x r}.Finite := by
  obtain ⟨M, hM⟩ := boundMid h N r
  refine (h.F.fin (M + 2)).subset ?_
  rintro x ⟨hx, p, q, e⟩
  refine ⟨hx, not_lt.1 fun hl => ?_⟩
  obtain ⟨a, ha, y, hy, e1, l1⟩ := h.F.split (i := 1) hx (by omega) (by omega)
  have l2 := h.F.len ha hy
  rw [e1] at l2
  obtain ⟨z, hz, b, hb, e2, l3⟩ := h.F.split (i := M + 1) hy (by omega) (by omega)
  have hp : ∃ p' : S, p * ↑a = (p' : WithOne S) := by
    induction p using w1_cases with
    | one => exact ⟨a, one_mul _⟩
    | coe p => exact ⟨p * a, rfl⟩
  have hq : ∃ q' : S, ↑b * q = (q' : WithOne S) := by
    induction q using w1_cases with
    | one => exact ⟨b, mul_one _⟩
    | coe q => exact ⟨b * q, rfl⟩
  obtain ⟨p', hp⟩ := hp
  obtain ⟨q', hq⟩ := hq
  have : p' * z * q' = r := by
    apply WithOne.coe_injective
    rw [WithOne.coe_mul, WithOne.coe_mul, ← hp, ← hq, ← e, ← e1, ← e2]
    simp only [WithOne.coe_mul, mul_assoc]
  have := hM z hz p' q' this
  omega

/-- Under (N) the union is residually finite. -/
theorem residuallyFinite_of_noFix (h : Dec F G ℓ) (N : NoFix F G) : ResiduallyFinite S := by
  intro r s hrs
  refine separated_of_ideal {x | ¬ Divides x r} ?_ ?_ (fun hr => hr ⟨1, 1, by simp⟩) hrs
  · intro x hx s
    constructor
    · rintro ⟨p, q, e⟩
      exact hx ⟨p * ↑s, q, by rw [← e, WithOne.coe_mul]; simp only [mul_assoc]⟩
    · rintro ⟨p, q, e⟩
      exact hx ⟨p, ↑s * q, by rw [← e, WithOne.coe_mul]; simp only [mul_assoc]⟩
  · refine ((divisors_fin_piece h N r).union (divisors_fin_piece h.swap N.swap r)).subset ?_
    intro x hx
    have hx' : Divides x r := not_not.1 hx
    exact (h.cover x).imp (fun a => ⟨a, hx'⟩) fun a => ⟨a, hx'⟩

end UNION2F
