import DENSQ2.FAlg

/-! # Rings cut out by valuation rings, and an element with poles exactly at given places -/

namespace DENSQ2
open Set Polynomial IntermediateField IsDedekindDomain
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] [IsFF k F]

/-- The elements lying in every valuation ring of the family `T`. -/
def cap {F : Type*} [Field F] (T : Set (ValuationSubring F)) : Subring F where
  carrier := {x | ∀ v ∈ T, x ∈ v}
  zero_mem' := fun v _ => v.zero_mem
  one_mem' := fun v _ => v.one_mem
  add_mem' := fun ha hb v hv => v.add_mem _ _ (ha v hv) (hb v hv)
  mul_mem' := fun ha hb v hv => v.mul_mem _ _ (ha v hv) (hb v hv)
  neg_mem' := fun ha v hv => v.neg_mem _ (ha v hv)

lemma mem_cap {F : Type*} [Field F] {T : Set (ValuationSubring F)} {x : F} :
    x ∈ cap T ↔ ∀ v ∈ T, x ∈ v := Iff.rfl

omit [IsFF k F] in
lemma const_mem_cap (T : Set (ValuationSubring F)) (c : k) : algebraMap k F c ∈ cap T :=
  fun v _ => const_mem v c

omit [IsFF k F] in
lemma aeval_mem_cap {T : Set (ValuationSubring F)} {w : F} (hw : w ∈ cap T) (p : k[X]) :
    aeval w p ∈ cap T := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact (cap T).mul_mem (const_mem_cap T _) ((cap T).pow_mem hw _)

/-- Valuation rings are integrally closed. -/
lemma mem_of_isIntegral {F : Type*} [Field F] {D : Subring F} {v : ValuationSubring F}
    (h : ∀ x ∈ D, x ∈ v) {x : F} (hx : IsIntegral D x) : x ∈ v := by
  let _ : Algebra D v := ((algebraMap D F).codRestrict v.toSubring fun ⟨_, hy⟩ => h _ hy).toAlgebra
  have : IsScalarTower D v F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : IsIntegral v x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact y.2

omit [Finite k] in
/-- Every element of `F` has a nonzero multiple by a polynomial in `w` that is integral over
`k[w]`. -/
lemma exists_integral {w : F} (hw : Transcendental k w) (x : F) :
    ∃ a : Pw k w, a ≠ 0 ∧ IsIntegral (Pw k w) ((a : F) * x) := by
  have := IsFF.finite hw
  have h1 : Algebra.IsAlgebraic (Pw k w) F := by
    have := IsLocalization.isAlgebraic k⟮w⟯ (nonZeroDivisors (Pw k w))
    exact Algebra.IsAlgebraic.trans (Pw k w) k⟮w⟯ F
  obtain ⟨a, ha, h⟩ := (h1.isAlgebraic x).exists_integral_multiple
  exact ⟨a, ha, by rwa [Algebra.smul_def] at h⟩

omit [IsFF k F] in
lemma integral_mem_cap {T : Set (ValuationSubring F)} {w : F} (hw : w ∈ cap T) {x : F}
    (hx : IsIntegral (Pw k w) x) : x ∈ cap T := fun v hv => by
  refine mem_of_isIntegral (D := (Pw k w).toSubring) (fun y hy => ?_) hx
  obtain ⟨p, rfl⟩ := mem_Pw.1 hy
  exact aeval_mem_cap hw p v hv

variable (k) in
/-- `cap T` is a Dedekind domain with fraction field `F` and finite quotients, as soon as it
contains a transcendental element. -/
theorem cap_facts {T : Set (ValuationSubring F)} {w : F} (hw : Transcendental k w)
    (hwT : w ∈ cap T) :
    IsFractionRing (cap T) F ∧ Ring.HasFiniteQuotients (cap T) ∧ IsDedekindDomain (cap T) := by
  have h1 : IsFractionRing (cap T) F := by
    refine IsFractionRing.of_field (cap T) F fun x => ?_
    obtain ⟨a, ha, h⟩ := exists_integral hw x
    have ha' : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
    obtain ⟨p, hp⟩ := mem_Pw.1 a.2
    refine ⟨⟨_, integral_mem_cap hwT h⟩, ⟨a, hp ▸ aeval_mem_cap hwT p⟩, ?_⟩
    change x = (a : F) * x / a
    field_simp
  have h2 : Ring.HasFiniteQuotients (cap T) := finiteQuotients k _ (const_mem_cap T) hw hwT
  refine ⟨h1, h2, (isDedekindDomain_iff (cap T) F).2 ⟨inferInstance, inferInstance, inferInstance, ?_⟩⟩
  exact fun {x} hx => ⟨⟨x, fun v hv => mem_of_isIntegral (D := cap T) (fun y hy => hy v hv) hx⟩, rfl⟩

/-! ## An element with a pole at `v₀` only, among the places where `w` is finite -/

/-- The places where `w` is finite, resp. infinite. -/
def fin (w : F) : Set (ValuationSubring F) := {v | w ∈ v}
def inf (w : F) : Set (ValuationSubring F) := {v | w ∉ v}

lemma unit_or {F : Type*} [Field F] (v : ValuationSubring F) {x : F} (hx : x ∉ v) :
    x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left hx

section comap
variable {R : Subring F} {v : ValuationSubring F} (h : ∀ x ∈ R, x ∈ v)

/-- The elements of `R` that are not units of `v`. -/
def under (h : ∀ x ∈ R, x ∈ v) : Ideal R :=
  (IsLocalRing.maximalIdeal v).comap (Subring.inclusion (S := R) (T := v.toSubring) h)

instance : (under h).IsPrime := Ideal.comap_isPrime _ _

omit [Finite k] [Algebra k F] [IsFF k F] in
lemma mem_under {x : R} : x ∈ under h ↔ (x : F) = 0 ∨ (x : F)⁻¹ ∉ v := by
  rw [under, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_iff_comm]
  push Not
  constructor
  · rintro ⟨h0, h1⟩
    exact IsUnit.of_mul_eq_one ⟨_, h1⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  · intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : (x : F) * (y : F) = 1 := congrArg Subtype.val hy
    exact ⟨left_ne_zero_of_mul_eq_one h2, inv_eq_of_mul_eq_one_right h2 ▸ y.2⟩

end comap

omit [Finite k] [Algebra k F] [IsFF k F] in
/-- A valuation ring containing a Dedekind domain is determined by the prime it cuts out. -/
lemma le_of_under_eq {R : Subring F} [IsDedekindDomain R] [IsFractionRing R F]
    {v v₀ : ValuationSubring F} (h : ∀ x ∈ R, x ∈ v) (h₀ : ∀ x ∈ R, x ∈ v₀)
    (hP : under h = under h₀) (h0 : under h ≠ ⊥) : v ≤ v₀ := by
  intro x hx
  let p : HeightOneSpectrum R := ⟨under h, inferInstance, h0⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ v₀.zero_mem
  have key : ∀ u : ValuationSubring F, ∀ hu : ∀ x ∈ R, x ∈ u, under h = under hu →
      ∀ d : R, d ∉ under h → (d : F) ≠ 0 ∧ (d : F)⁻¹ ∈ u := by
    intro u hu hE d hd
    rw [hE, mem_under] at hd
    push Not at hd
    exact hd
  obtain ⟨n, ⟨d, hd⟩, H | H⟩ := p.exists_primeCompl_mul_eq_or_mul_eq x
  · obtain ⟨h1, h2⟩ := key v₀ h₀ hP d hd
    have : x = (n : F) * (d : F)⁻¹ := (eq_mul_inv_iff_mul_eq₀ h1).2 H
    rw [this]
    exact v₀.mul_mem _ _ (h₀ _ n.2) h2
  · have H' : x * (n : F) = d := H
    obtain ⟨h1, h2⟩ := key v h rfl d hd
    have hn0 : (n : F) ≠ 0 := by
      intro h; rw [h, mul_zero] at H'; exact h1 H'.symm
    have hn : n ∉ under h := by
      rw [mem_under]
      push Not
      refine ⟨hn0, ?_⟩
      have : (n : F)⁻¹ = x * (d : F)⁻¹ := by rw [← H']; field_simp
      rw [this]
      exact v.mul_mem _ _ hx h2
    obtain ⟨_, h3⟩ := key v₀ h₀ hP n hn
    have : x = (d : F) * (n : F)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hn0).2 H'
    rw [this]
    exact v₀.mul_mem _ _ (h₀ _ d.2) h3

variable (k) in
include k in
/-- There is `f` with a pole at `v₀`, and no other pole among the places where `w` is finite. -/
lemma exists_pole_fin {v₀ : ValuationSubring F} {w : F} (hw0 : w ≠ 0) (hwv : w ∈ v₀)
    (hwi : w⁻¹ ∉ v₀) : ∃ f : F, f ∉ v₀ ∧ ∀ v, w ∈ v → v ≠ v₀ → f ∈ v := by
  have hw : Transcendental k w := fun h => transcendental_of_notMem (k := k) hwi h.inv
  set R := cap (fin w) with hR
  have hwR : w ∈ R := fun v hv => hv
  obtain ⟨_, _, _⟩ := cap_facts k hw hwR
  have h₀ : ∀ x ∈ R, x ∈ v₀ := fun x hx => hx v₀ hwv
  let ω : R := ⟨w, hwR⟩
  have hω0 : ω ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  set P := under h₀ with hP
  have hωP : ω ∈ P := (mem_under h₀).2 (Or.inr hwi)
  have hP0 : P ≠ ⊥ := fun h => hω0 (by rw [h] at hωP; exact Ideal.mem_bot.1 hωP)
  have hPm : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 inferInstance
  have hfm : FiniteMultiplicity P (Ideal.span {ω}) :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact hPm.ne_top)
      (by simpa using hω0)
  obtain ⟨J, hJ, hPJ⟩ := hfm.exists_eq_pow_mul_and_not_dvd
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at hPJ
  obtain ⟨b, hbJ, hbP⟩ := hPJ
  rw [hP, mem_under] at hbP
  push Not at hbP
  refine ⟨(b : F) / w, fun h => ?_, fun v hv hne => ?_⟩
  · apply hwi
    have : w⁻¹ = (b : F)⁻¹ * (b / w) := by have := hbP.1; field_simp
    rw [this]
    exact v₀.mul_mem _ _ hbP.2 h
  · have h : ∀ x ∈ R, x ∈ v := fun x hx => hx v hv
    by_cases hwi' : w⁻¹ ∈ v
    · rw [div_eq_mul_inv]; exact v.mul_mem _ _ (h _ b.2) hwi'
    have hQ : ω ∈ under h := (mem_under h).2 (Or.inr hwi')
    have hQ0 : under h ≠ ⊥ := fun h => hω0 (by rw [h] at hQ; exact Ideal.mem_bot.1 hQ)
    have hPQ : ¬ P ≤ under h := by
      intro hle
      have hE : P = under h := hPm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
      exact hne (le_antisymm (le_of_under_eq h h₀ hE.symm hQ0) (le_of_under_eq h₀ h hE hP0))
    obtain ⟨c, hcP, hcQ⟩ := SetLike.not_le_iff_exists.1 hPQ
    set e := multiplicity P (Ideal.span {ω})
    have hce : c ^ e ∉ under h := fun h' => hcQ (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h')
    rw [mem_under] at hce
    push Not at hce
    have h1 : c ^ e * b ∈ Ideal.span {ω} := by
      rw [hJ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hcP e) hbJ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 : (r : F) * w = ((c ^ e : R) : F) * b := congrArg Subtype.val hr
    have h3 : (b : F) / w = r * ((c ^ e : R) : F)⁻¹ := by
      have := hce.1
      rw [div_eq_iff hw0, mul_right_comm, h2]
      field_simp
    rw [h3]
    exact v.mul_mem _ _ (h _ r.2) hce.2

/-! ## The finite-index argument -/

omit [IsFF k F] in
lemma trivialOn (v : ValuationSubring F) : v.valuation.IsTrivialOn k :=
  ⟨fun c hc => by
    have h1 := (v.valuation_le_one_iff _).2 (const_mem v c)
    have h2 := (v.valuation_le_one_iff _).2 (const_mem v c⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    refine le_antisymm h1 ?_
    have h3 : v.valuation (algebraMap k F c) ≠ 0 := by simpa using hc
    exact (inv_le_one₀ (zero_lt_iff.2 h3)).1 h2⟩

omit [IsFF k F] in
lemma val_aeval {v : ValuationSubring F} {w : F} (hw : w ∉ v) {p : k[X]} (hp : p ≠ 0) :
    v.valuation (aeval w p) = v.valuation w ^ p.natDegree := by
  have := trivialOn (k := k) v
  refine Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X w ?_ hp
  exact not_le.1 fun h => hw ((v.valuation_le_one_iff _).1 h)

omit [IsFF k F] in
/-- An element integral over `k[w]` has poles of bounded order at the places where `w` is
infinite. -/
lemma integral_bound {w x : F} (hx : IsIntegral (Pw k w) x) :
    ∃ C : ℕ, ∀ v ∈ inf w, x * (w ^ C)⁻¹ ∈ v := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose c hc using fun i => mem_Pw.1 (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup fun i => (c i).natDegree, fun v hv => ?_⟩
  set C := (Finset.range p.natDegree).sup fun i => (c i).natDegree
  set ν := v.valuation
  have hw1 : 1 < ν w := not_le.1 fun h => hv ((v.valuation_le_one_iff _).1 h)
  have hw0 : w ≠ 0 := fun h => hv (h ▸ v.zero_mem)
  by_contra hcon
  have h1 : ν w ^ C < ν x := by
    have h2 : 1 < ν (x * (w ^ C)⁻¹) := not_le.1 fun h => hcon ((v.valuation_le_one_iff _).1 h)
    rw [map_mul, map_inv₀, map_pow, ← div_eq_mul_inv] at h2
    exact (one_lt_div₀ (pow_pos (zero_lt_one.trans hw1) _)).1 h2
  have hx1 : 1 < ν x := (one_le_pow₀ hw1.le).trans_lt h1
  have hx0 : 0 < ν x := zero_lt_one.trans hx1
  have h3 : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, aeval w (c i) * x ^ i := by
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hpx
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hpx]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]; rfl
  have h4 : ν (∑ i ∈ Finset.range p.natDegree, aeval w (c i) * x ^ i) < ν x ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_pos hx0 _).ne' fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h5 : ν (aeval w (c i)) ≤ ν w ^ C := by
      by_cases h0 : c i = 0
      · rw [h0, map_zero, map_zero]; exact zero_le
      · rw [val_aeval hv h0]
        exact pow_le_pow_right₀ hw1.le (Finset.le_sup (f := fun i => (c i).natDegree) hi)
    rw [map_mul, map_pow]
    calc ν (aeval w (c i)) * ν x ^ i ≤ ν w ^ C * ν x ^ i := by gcongr
      _ < ν x * ν x ^ i := by
        exact mul_lt_mul_of_pos_right h1 (pow_pos hx0 _)
      _ = ν x ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ ν x ^ p.natDegree := pow_le_pow_right₀ hx1.le hi'
  rw [← Valuation.map_neg, ← h3, map_pow] at h4
  exact lt_irrefl _ h4

omit [IsFF k F] in
/-- `k(w) = k[w] + (finite set) + w^{-C} (functions finite at infinity)`. -/
lemma split_rat {w : F} (hw : Transcendental k w) (C : ℕ) {x : F} (hx : x ∈ k⟮w⟯) :
    ∃ r : k[X], ∃ φ : degreeLT k C, ∃ h ∈ cap (inf w),
      x = aeval w r + aeval w (φ : k[X]) * (w ^ C)⁻¹ + h * (w ^ C)⁻¹ := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (isAlgebraic_zero)
  have hinj := transcendental_iff_injective.1 hw
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k x).1 hx
  by_cases hq : q = 0
  · exact ⟨0, 0, 0, (cap _).zero_mem, by simp [hq]⟩
  have hqw : aeval w q ≠ 0 := fun h => hq (hinj (by simpa using h))
  set Q := X ^ C * p / q
  set r₀ := X ^ C * p % q
  have h1 : q * Q + r₀ = X ^ C * p := EuclideanDomain.div_add_mod _ _
  have hX : (X ^ C : k[X]).Monic := monic_X_pow C
  have h2 : Q %ₘ X ^ C + X ^ C * (Q /ₘ X ^ C) = Q := modByMonic_add_div _ _
  refine ⟨Q /ₘ X ^ C, ⟨Q %ₘ X ^ C, ?_⟩, aeval w r₀ / aeval w q, ?_, ?_⟩
  · rw [mem_degreeLT]
    simpa using degree_modByMonic_lt Q hX
  · intro v hv
    by_cases hr : r₀ = 0
    · rw [hr, map_zero, zero_div]; exact v.zero_mem
    have hv1 : 1 < v.valuation w := not_le.1 fun h => hv ((v.valuation_le_one_iff _).1 h)
    rw [← v.valuation_le_one_iff, map_div₀, val_aeval hv hr, val_aeval hv hq]
    refine div_le_one_of_le₀ (pow_le_pow_right₀ hv1.le ?_) zero_le
    exact natDegree_le_natDegree (degree_mod_lt _ hq).le
  · have h3 := congrArg (aeval w) h1
    have h4 := congrArg (aeval w) h2
    simp only [map_add, map_mul, map_pow, aeval_X] at h3 h4
    change _ = _ + aeval w (Q %ₘ X ^ C) * _ + _
    field_simp
    linear_combination -h3 + (aeval w q) * (-h4)

variable (k) in
include k in
/-- **Existence of a pole at exactly one place.** -/
theorem exists_pole {v₀ : ValuationSubring F} (hv₀ : v₀ ≠ ⊤) :
    ∃ x : F, x ∉ v₀ ∧ ∀ v, v ≠ v₀ → x ∈ v := by
  classical
  obtain ⟨w, hw0, hwv, hwi⟩ := exists_small hv₀
  have hw : Transcendental k w := fun h => transcendental_of_notMem (k := k) hwi h.inv
  obtain ⟨f, hf₀, hf⟩ := exists_pole_fin k hw0 hwv hwi
  have := IsFF.finite hw
  let β₀ := Module.finBasis k⟮w⟯ F
  choose a ha0 ha using fun i => exists_integral hw (β₀ i)
  have ha0' : ∀ i, (a i : F) ≠ 0 := fun i h => ha0 i (Subtype.ext h)
  choose C hC using fun i => integral_bound (ha i)
  set M := Finset.univ.sup C
  have hM : ∀ i, (a i : F) * β₀ i * (w ^ M)⁻¹ ∈ cap (inf w) := by
    intro i v hv
    have h1 : (a i : F) * β₀ i * (w ^ M)⁻¹ =
        ((a i : F) * β₀ i * (w ^ C i)⁻¹) * (w⁻¹) ^ (M - C i) := by
      have h2 : M = C i + (M - C i) := (Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ i))).symm
      conv_lhs => rw [h2, pow_add, mul_inv]
      rw [inv_pow]; ring
    rw [h1]
    exact v.mul_mem _ _ (hC i v hv) (pow_mem ((v.mem_or_inv_mem w).resolve_left hv) _)
  have hdec : ∀ x : F, ∃ φ : Fin (Module.finrank k⟮w⟯ F) → degreeLT k M,
      ∃ r ∈ cap (fin w), ∃ h ∈ cap (inf w),
        x = (∑ i, aeval w (φ i : k[X]) * (w ^ M)⁻¹ * (a i * β₀ i)) + r + h := by
    intro x
    have h1 : ∀ i, (β₀.repr x i : F) * (a i : F)⁻¹ ∈ k⟮w⟯ := fun i => by
      refine mul_mem (β₀.repr x i).2 (inv_mem ?_)
      obtain ⟨p, hp⟩ := mem_Pw.1 (a i).2
      exact (IntermediateField.algebra_adjoin_le_adjoin k {w}) (a i).2
    choose r φ h hh hx using fun i => split_rat hw M (h1 i)
    refine ⟨φ, ∑ i, aeval w (r i) * (a i * β₀ i), sum_mem fun i _ => ?_,
      ∑ i, h i * (a i * β₀ i * (w ^ M)⁻¹), sum_mem fun i _ => ?_, ?_⟩
    · exact (cap _).mul_mem (aeval_mem_cap (fun v hv => hv) _)
        (integral_mem_cap (fun v hv => hv) (ha i))
    · exact (cap _).mul_mem (hh i) (hM i)
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      conv_lhs => rw [← β₀.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (β₀.repr x i : F) = ((β₀.repr x i : F) * (a i : F)⁻¹) * a i := by
        have := ha0' i; field_simp
      rw [IntermediateField.smul_def, smul_eq_mul, h2, hx i]
      ring
  choose φ r hr h hh hx using hdec
  have : Finite (degreeLT k M) := by
    have : Module.Finite k (degreeLT k M) := Module.Finite.equiv (degreeLTEquiv k M).symm
    exact Module.finite_of_finite k
  obtain ⟨m, n, hmn, hE⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => φ (f ^ n)
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm hE.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  have hdiff : f ^ n - f ^ m = (r (f ^ n) - r (f ^ m)) + (h (f ^ n) - h (f ^ m)) := by
    have e1 := hx (f ^ n)
    have e2 := hx (f ^ m)
    rw [hE] at e2
    linear_combination e1 - e2
  have hrr := (cap _).sub_mem (hr (f ^ n)) (hr (f ^ m))
  have hhh := (cap _).sub_mem (hh (f ^ n)) (hh (f ^ m))
  refine ⟨h (f ^ n) - h (f ^ m), fun hin => ?_, fun v hne => ?_⟩
  · have h1 : f ^ n - f ^ m ∈ v₀ := hdiff ▸ v₀.add_mem _ _ (hrr v₀ hwv) hin
    set ν := v₀.valuation
    have hf1 : 1 < ν f := not_le.1 fun h => hf₀ ((v₀.valuation_le_one_iff _).1 h)
    have h2 : ν (f ^ n - f ^ m) = ν (f ^ n) := by
      refine Valuation.map_sub_eq_of_lt_left _ ?_
      rw [map_pow, map_pow]
      exact pow_lt_pow_right₀ hf1 hlt
    rw [← v₀.valuation_le_one_iff, h2, map_pow] at h1
    exact absurd h1 (not_le.2 (one_lt_pow₀ hf1 (by omega)))
  · by_cases hv : w ∈ v
    · have h1 : h (f ^ n) - h (f ^ m) = f ^ n - f ^ m - (r (f ^ n) - r (f ^ m)) := by
        rw [hdiff]; ring
      rw [h1]
      have hfv := hf v hv hne
      exact sub_mem (sub_mem (pow_mem hfv _) (pow_mem hfv _)) (hrr v hv)
    · exact hhh v hv

variable (k) in
include k in
/-- An element whose poles are exactly the places in the finite set `S`. -/
theorem exists_poles (S : Finset (ValuationSubring F)) (hS : ∀ v ∈ S, v ≠ ⊤) :
    ∃ t : F, ∀ v, t ∈ v ↔ v ∉ S := by
  classical
  choose! x hx₀ hx using fun v (hv : v ∈ S) => exists_pole k (hS v hv)
  refine ⟨∑ v ∈ S, x v, fun v => ⟨fun h hv => ?_, fun hv => ?_⟩⟩
  · rw [← Finset.add_sum_erase S x hv] at h
    have h1 : ∑ u ∈ S.erase v, x u ∈ v := sum_mem fun u hu =>
      hx u (Finset.mem_of_mem_erase hu) v (Finset.ne_of_mem_erase hu).symm
    exact hx₀ v hv (by simpa using sub_mem h h1)
  · exact sum_mem fun u hu => hx u hu v (by rintro rfl; exact hv hu)

end DENSQ2
