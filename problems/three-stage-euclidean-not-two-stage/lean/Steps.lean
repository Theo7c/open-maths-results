import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! One-variable extensions of subrings of a field, controlled by valuation rings. -/

open Polynomial

namespace ThreeStageEuclidean

variable {K : Type} [Field K]

/-! ### 1. Existence of valuation rings -/

lemma chev' (A : Subring K) (P : Ideal A) [hP : P.IsPrime] :
    ∃ V : ValuationSubring K, (∀ a : A, V.valuation (a : K) ≤ 1) ∧
      ∀ a : A, a ∈ P ↔ V.valuation (a : K) < 1 := by
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  have hle : ∀ a : A, (a : K) ∈ V := fun a => hV.1 (LocalSubring.le_ofPrime A P a.2)
  refine ⟨V, fun a => (V.valuation_le_one_iff _).2 (hle a), fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : (a : K) ∈ V.nonunits := by
      rw [← SetLike.mem_coe, ← V.image_maximalIdeal]
      refine (Set.image_mono <| ((IsLocalRing.local_hom_TFAE _).out 0 2).mp hV.2) ?_
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P, Ideal.map_map]
      exact ⟨_, Ideal.mem_map_of_mem _ ha, rfl⟩
    exact h1
  · by_contra hn
    have hu : IsUnit (algebraMap A (LocalSubring.ofPrime A P).toSubring a) :=
      IsLocalization.map_units (M := P.primeCompl) _ ⟨a, hn⟩
    obtain ⟨⟨b, hb⟩, hab⟩ := isUnit_iff_exists_inv.1 hu
    have hab' : (a : K) * b = 1 := congrArg Subtype.val hab
    have hb' := (V.valuation_le_one_iff _).2 (hV.1 hb)
    have := congrArg V.valuation hab'
    rw [map_mul, map_one] at this
    exact absurd this (mul_lt_one_of_lt_of_le ha hb').ne

lemma chev {A : Type} [CommRing A] (φ : A →+* K) (hφ : Function.Injective φ) (P : Ideal A)
    [hP : P.IsPrime] :
    ∃ V : ValuationSubring K, (∀ a, V.valuation (φ a) ≤ 1) ∧
      ∀ a, a ∈ P ↔ V.valuation (φ a) < 1 := by
  let e : A ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  obtain ⟨V, h1, h2⟩ := chev' φ.range (P.comap e.symm.toRingHom)
  refine ⟨V, fun a => h1 (e a), fun a => ?_⟩
  rw [← show ((e a : φ.range) : K) = φ a from rfl, ← h2 (e a), Ideal.mem_comap]
  simp

/-- A nonunit of a subring is a nonunit of some valuation ring containing the subring. -/
lemma exists_nonunit (D : Subring K) (b : D) (hb : ¬ IsUnit b) :
    ∃ V : ValuationSubring K, (∀ c ∈ D, V.valuation c ≤ 1) ∧ V.valuation (b : K) < 1 := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {b})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have := hM.isPrime
  obtain ⟨V, h1, h2⟩ := chev' D M
  exact ⟨V, fun c hc => h1 ⟨c, hc⟩, (h2 b).1 (hle (Ideal.mem_span_singleton_self b))⟩

/-! ### 2. Extending a valuation to a new variable with transcendental residue -/

variable (L : Subfield K)

/-- The valuation ring of `L` cut out by `V`. -/
abbrev OO (V : ValuationSubring K) : ValuationSubring L := V.comap L.subtype

/-- Evaluation at `t` of polynomials over `OO L V`. -/
noncomputable def ev (V : ValuationSubring K) (t : K) : (OO L V)[X] →+* K :=
  eval₂RingHom (L.subtype.comp (OO L V).subtype) t

/-- `W` agrees with `V` on `L`, and `t` has transcendental residue in `W`. -/
def Gauss (V W : ValuationSubring K) (t : K) : Prop :=
  (∀ c ∈ L, W.valuation c ≤ 1 ↔ V.valuation c ≤ 1) ∧
  (∀ p, W.valuation (ev L V t p) ≤ 1) ∧
  ∀ p, W.valuation (ev L V t p) < 1 ↔ p.map (IsLocalRing.residue (OO L V)) = 0

variable {L}

lemma exists_gauss (V : ValuationSubring K) {t : K} (ht : Transcendental L t) :
    ∃ W, Gauss L V W t := by
  let P : Ideal (OO L V)[X] := RingHom.ker (mapRingHom (IsLocalRing.residue (OO L V)))
  have : P.IsPrime := RingHom.ker_isPrime _
  have hinj : Function.Injective (ev L V t) := by
    have h : ev L V t = (aeval (R := L) t).toRingHom.comp (mapRingHom (OO L V).subtype) := by
      ext x
      · simp [ev]; rfl
      · simp [ev]
    rw [h]
    exact (transcendental_iff_injective.1 ht).comp
      (map_injective _ (fun a b h => Subtype.ext h))
  obtain ⟨W, h1, h2⟩ := chev (ev L V t) hinj P
  have h3 : ∀ p, W.valuation (ev L V t p) < 1 ↔ p.map (IsLocalRing.residue (OO L V)) = 0 :=
    fun p => (h2 p).symm.trans Iff.rfl
  have hC : ∀ c : OO L V, ev L V t (C c) = ((c : L) : K) := fun c => by simp [ev]
  refine ⟨W, fun c hc => ⟨fun h => ?_, fun h => ?_⟩, h1, h3⟩
  · by_contra hn
    push Not at hn
    have hc0 : c ≠ 0 := by rintro rfl; simp at hn
    have hi : V.valuation c⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hn
    let c' : OO L V := ⟨⟨c⁻¹, L.inv_mem hc⟩, (V.valuation_le_one_iff _).1 hi.le⟩
    have hnu : ¬ IsUnit c' := by
      intro hu
      obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.1 hu
      have hd' : c⁻¹ * ((d : L) : K) = 1 := congrArg (fun x : OO L V => ((x : L) : K)) hd
      have hdV : V.valuation ((d : L) : K) ≤ 1 := (V.valuation_le_one_iff _).2 d.2
      have := congrArg V.valuation hd'
      rw [map_mul, map_one] at this
      exact absurd this (mul_lt_one_of_lt_of_le hi hdV).ne
    have := (h3 (C c')).2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu),
        C_0])
    rw [hC] at this
    have h5 : W.valuation c⁻¹ < 1 := this
    rw [map_inv₀] at h5
    exact absurd h (not_le.2 ((inv_lt_one₀ (zero_lt_iff.2 (by simpa using hc0))).1 h5))
  · have := h1 (C ⟨⟨c, hc⟩, (V.valuation_le_one_iff _).1 h⟩)
    rwa [hC] at this

lemma Gauss.lt {V W : ValuationSubring K} {t : K} (h : Gauss L V W t) {c : K} (hc : c ∈ L) :
    W.valuation c < 1 ↔ V.valuation c < 1 := by
  rcases eq_or_ne c 0 with rfl | h0
  · simp
  have := h.1 c⁻¹ (L.inv_mem hc)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0)),
    inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at this
  rw [← not_le, ← not_le, this]

lemma Gauss.eq {V W : ValuationSubring K} {t : K} (h : Gauss L V W t) {c : K} (hc : c ∈ L) :
    W.valuation c = 1 ↔ V.valuation c = 1 := by
  have h1 := h.1 c hc
  have h2 := h.lt hc
  constructor <;> intro h3
  · exact (h1.1 h3.le).eq_of_not_lt fun h4 => (h2.2 h4).ne h3
  · exact (h1.2 h3.le).eq_of_not_lt fun h4 => (h2.1 h4).ne h3

/-- An element of `L` that is integral for `V`, as an element of `OO L V`. -/
def mk (V : ValuationSubring K) (c : K) (hc : c ∈ L) (h : V.valuation c ≤ 1) : OO L V :=
  ⟨⟨c, hc⟩, (V.valuation_le_one_iff _).1 h⟩

@[simp] lemma ev_mk (V : ValuationSubring K) (t c : K) (hc : c ∈ L) (h : V.valuation c ≤ 1) :
    ev L V t (C (mk V c hc h)) = c := by simp [ev, mk]

@[simp] lemma ev_X (V : ValuationSubring K) (t : K) : ev L V t X = t := by simp [ev]

lemma res_ne {V : ValuationSubring K} {c : K} (hc : c ∈ L) (h : V.valuation c = 1) :
    IsLocalRing.residue (OO L V) (mk V c hc h.le) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  have h0 : c ≠ 0 := by rintro rfl; simp at h
  refine isUnit_iff_exists_inv.2 ⟨mk V c⁻¹ (L.inv_mem hc) (by rw [map_inv₀, h, inv_one]), ?_⟩
  exact Subtype.ext (Subtype.ext (mul_inv_cancel₀ h0))

lemma Gauss.var {V W : ValuationSubring K} {t : K} (h : Gauss L V W t) {β : K} (hβ : β ∈ L)
    (hb : V.valuation β ≤ 1) : W.valuation (β + t) = 1 := by
  have h1 := h.2.1 (C (mk V β hβ hb) + X)
  have h2 := (h.2.2 (C (mk V β hβ hb) + X)).not
  rw [map_add, ev_mk, ev_X] at h1 h2
  refine h1.eq_of_not_lt (h2.2 fun h3 => ?_)
  rw [Polynomial.map_add, map_C, map_X, add_comm] at h3
  exact X_add_C_ne_zero _ h3

lemma Gauss.t {V W : ValuationSubring K} {t : K} (h : Gauss L V W t) : W.valuation t = 1 := by
  simpa using h.var L.zero_mem (by simp)

/-- A linear form in `t` is at least as large as each of its coefficients. -/
lemma Gauss.lin {V W : ValuationSubring K} {t : K} (h : Gauss L V W t) {a b : K} (ha : a ∈ L)
    (hb : b ∈ L) : W.valuation a ≤ W.valuation (a + t * b) ∧
      W.valuation b ≤ W.valuation (a + t * b) := by
  rcases le_total (W.valuation a) (W.valuation b) with hab | hab
  · rcases eq_or_ne b 0 with rfl | h0
    · simp at hab; simp [hab]
    have hq : V.valuation (a / b) ≤ 1 := by
      rw [← h.1 _ (L.div_mem ha hb), map_div₀]
      exact div_le_one_of_le₀ hab (zero_le)
    have : W.valuation (a + t * b) = W.valuation b := by
      rw [show a + t * b = (a / b + t) * b by field_simp, map_mul,
        h.var (L.div_mem ha hb) hq, one_mul]
    rw [this]; exact ⟨hab, le_rfl⟩
  · rcases eq_or_ne a 0 with rfl | h0
    · simp at hab; simp [hab]
    have hq : V.valuation (b / a) ≤ 1 := by
      rw [← h.1 _ (L.div_mem hb ha), map_div₀]
      exact div_le_one_of_le₀ hab (zero_le)
    have h1 := h.2.1 (C 1 + X * C (mk V _ (L.div_mem hb ha) hq))
    have h2 := (h.2.2 (C 1 + X * C (mk V _ (L.div_mem hb ha) hq))).not
    have h3 : W.valuation (1 + t * (b / a)) = 1 := by
      rw [map_add, map_mul, ev_mk, ev_X, C_1, map_one] at h1 h2
      refine h1.eq_of_not_lt (h2.2 fun h3 => ?_)
      have := congrArg (fun p => coeff p 0) h3
      simp at this
    have : W.valuation (a + t * b) = W.valuation a := by
      rw [show a + t * b = a * (1 + t * (b / a)) by field_simp, map_mul, h3, mul_one]
    rw [this]; exact ⟨le_rfl, hab⟩

/-! ### 3. Rational functions that are units away from one prime -/

lemma places {t : K} (ht : Transcendental L t) {p : L[X]} (hp : Prime p) :
    ∃ V : ValuationSubring K, (∀ q : L[X], V.valuation (aeval t q) ≤ 1) ∧
      ∀ q : L[X], p ∣ q ↔ V.valuation (aeval t q) < 1 := by
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  obtain ⟨V, h1, h2⟩ := chev (aeval (R := L) t).toRingHom (transcendental_iff_injective.1 ht)
    (Ideal.span {p})
  exact ⟨V, h1, fun q => Ideal.mem_span_singleton.symm.trans (h2 q)⟩

lemma const_unit {t : K} {V : ValuationSubring K} (h : ∀ q : L[X], V.valuation (aeval t q) ≤ 1)
    {c : K} (hc : c ∈ L) (h0 : c ≠ 0) : V.valuation c = 1 := by
  have h1 : V.valuation c ≤ 1 := by
    have := h (C ⟨c, hc⟩); rwa [aeval_C] at this
  have h2 : V.valuation c⁻¹ ≤ 1 := by
    have := h (C ⟨c⁻¹, L.inv_mem hc⟩); rwa [aeval_C] at this
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at h2
  exact le_antisymm h1 h2

lemma only_prime {d : L[X]} (hd : IsUnit d ∨ Prime d) {F : L[X]} (hF : F ≠ 0)
    (h : ∀ p, Prime p → p ∣ F → p ∣ d) : ∃ (k : ℕ) (c : L), c ≠ 0 ∧ F = C c * d ^ k := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hF
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hu
    exact ⟨0, c, hc.ne_zero, by simp⟩
  | mul a i ha hi ih =>
    obtain ⟨k, c, hc, rfl⟩ := ih ha fun p hp hpa => h p hp (hpa.mul_left _)
    have hid := h i hi.prime (dvd_mul_right _ _)
    rcases hd with hd | hd
    · exact absurd (isUnit_of_dvd_unit hid hd) hi.not_isUnit
    · obtain ⟨u, hu⟩ := hi.associated_of_dvd hd.irreducible hid
      obtain ⟨e, he, hue⟩ := Polynomial.isUnit_iff.1 (u⁻¹).isUnit
      refine ⟨k + 1, c * e, mul_ne_zero hc he.ne_zero, ?_⟩
      have : i = d * C e := by rw [hue, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this, C_mul]; ring

/-- Elements of `L(t)`. -/
def Rat (L : Subfield K) (t x : K) : Prop := ∃ F G : L[X], x = aeval t F / aeval t G

lemma unit_form {t : K} (ht : Transcendental L t) {d : L[X]} (hd : IsUnit d ∨ Prime d) {x : K}
    (hx0 : x ≠ 0) (hx : Rat L t x)
    (h : ∀ V : ValuationSubring K, (∀ q : L[X], V.valuation (aeval t q) ≤ 1) →
      V.valuation (aeval t d) = 1 → V.valuation x = 1) :
    ∃ (k : ℕ) (c : K), c ∈ L ∧ c ≠ 0 ∧ (x = c * aeval t d ^ k ∨ x = c * (aeval t d ^ k)⁻¹) := by
  obtain ⟨F, G, hFG⟩ := hx
  have hF : F ≠ 0 := by rintro rfl; simp at hFG; exact hx0 hFG
  have hG : G ≠ 0 := by rintro rfl; simp at hFG; exact hx0 hFG
  obtain ⟨F', G', e, hcop, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors F hF G
  have hinj := transcendental_iff_injective.1 ht
  have hne : ∀ q : L[X], q ≠ 0 → aeval t q ≠ 0 := fun q hq h0 =>
    hq (hinj (h0.trans (map_zero _).symm))
  have he := left_ne_zero_of_mul hF
  have hF' := right_ne_zero_of_mul hF
  have hG' := right_ne_zero_of_mul hG
  have hx1 : x * aeval t G' = aeval t F' := by
    have := hne _ he; have := hne _ hG'
    rw [hFG, map_mul, map_mul]; field_simp
  have key : ∀ p, Prime p → p ∣ F' ∨ p ∣ G' → p ∣ d := by
    intro p hp hor
    by_contra hpd
    obtain ⟨V, h1, h2⟩ := places ht hp
    have hvx := h V h1 ((h1 d).eq_of_not_lt ((h2 d).not.1 hpd))
    have hv := congrArg V.valuation hx1
    rw [map_mul, hvx, one_mul] at hv
    have h3 : p ∣ F' ∧ p ∣ G' := by
      rw [h2, h2, hv, and_self]
      rw [h2, h2, hv, or_self] at hor
      exact hor
    exact hp.not_isUnit (hcop h3.1 h3.2)
  obtain ⟨m, a, ha, hFa⟩ := only_prime hd hF' fun p hp hpF => key p hp (Or.inl hpF)
  obtain ⟨n, b, hb, hGb⟩ := only_prime hd hG' fun p hp hpG => key p hp (Or.inr hpG)
  have hd0 : aeval t d ≠ 0 := hne _ (by
    rcases hd with hd | hd
    exacts [hd.ne_zero, hd.ne_zero])
  have ha' : (a : K) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hb' : (b : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  rw [hFa, hGb, map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_C] at hx1
  change x * ((b : K) * aeval t d ^ n) = (a : K) * aeval t d ^ m at hx1
  have hx2 : x = (a : K) * aeval t d ^ m / ((b : K) * aeval t d ^ n) :=
    eq_div_of_mul_eq (mul_ne_zero hb' (pow_ne_zero _ hd0)) hx1
  rcases le_total n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine ⟨k, a / b, L.div_mem a.2 b.2, div_ne_zero ha' hb', Or.inl ?_⟩
    rw [hx2, pow_add]; field_simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine ⟨k, a / b, L.div_mem a.2 b.2, div_ne_zero ha' hb', Or.inr ?_⟩
    rw [hx2, pow_add]; field_simp

end ThreeStageEuclidean
