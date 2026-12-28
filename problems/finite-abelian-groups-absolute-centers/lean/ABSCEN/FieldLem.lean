import Mathlib

/-! Semilinear maps on finite fields. -/

namespace ABSCEN

open Polynomial

/-- An additive map `φ` of a finite field that twists scalars `χ a` into `χ (θ a)` twists them by a
Frobenius power. -/
theorem frob_of_semilinear {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Finite E] [CharP E p]
    {A : Type*} [CommGroup A] (χ : A →* Eˣ) (θ : A →* A) (φ : E →+ E) (h1 : φ 1 ≠ 0)
    (h : ∀ a x, φ ((χ a : E) * x) = (χ (θ a) : E) * φ x) :
    ∃ t : ℕ, ∀ a, χ (θ a) = χ a ^ (p ^ t) := by
  classical
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  obtain ⟨⟨_, a0, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨ζ, hζ⟩ : ∃ z : E, z = ((χ a0 : Eˣ) : E) := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ z : E, z = ((χ (θ a0) : Eˣ) : E) := ⟨_, rfl⟩
  have hh : ∀ y, φ (ζ * y) = ζ' * φ y := fun y => by rw [hζ, hζ', h]
  have hpoly : ∀ P : (ZMod p)[X], ∀ x, φ (aeval ζ P * x) = aeval ζ' P * φ x := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => intro x; simp only [map_add, add_mul, hP, hQ]
    | monomial n c =>
      have hpow : ∀ n : ℕ, ∀ x, φ (ζ ^ n * x) = ζ' ^ n * φ x := by
        intro n
        induction n with
        | zero => intro x; simp
        | succ n ih => intro x; rw [pow_succ, mul_assoc, ih, hh, pow_succ, mul_assoc]
      intro x
      have hs : ∀ y, φ (c • y) = c • φ y := fun y => ZMod.map_smul φ c y
      rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc,
        hs, hpow, smul_mul_assoc]
  have hroot : aeval ζ' (minpoly (ZMod p) ζ) = 0 := by
    have := hpoly (minpoly (ZMod p) ζ) 1
    rw [minpoly.aeval, zero_mul, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right h1
  have hint : IsIntegral (ZMod p) ζ := Algebra.IsIntegral.isIntegral ζ
  have hconj : IsConjRoot (ZMod p) ζ' ζ :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hroot (minpoly.monic hint)).symm
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hconj
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) E).2 σ
  have key : χ (θ a0) = χ a0 ^ (p ^ (n : ℕ)) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hζ, ← hζ', ← hσ, ← hn]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  refine ⟨n, fun a => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨χ a, a, rfl⟩)
  have hk' : χ a = χ (a0 ^ k) := by
    rw [map_zpow]; exact (congrArg Subtype.val hk).symm
  have h2 : χ (θ a) = χ (θ (a0 ^ k)) := by
    apply Units.ext
    apply mul_right_cancel₀ h1
    rw [← h, ← h, hk']
  rw [h2, hk', map_zpow, map_zpow, map_zpow, key, ← zpow_natCast, ← zpow_natCast, zpow_comm]

/-- Frobenius twist on an additive subgroup of a finite field. -/
theorem flex_one {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Finite E] [CharP E p]
    (V : AddSubgroup E) (t : ℕ) :
    ∃ φ : V →+ V, Function.Injective φ ∧ ∀ (y : E) (hy : ∀ v ∈ V, y * v ∈ V) (v : V),
      (φ ⟨y * v, hy v v.2⟩ : E) = y ^ (p ^ t) * φ v := by
  classical
  have hpow : ∀ y : E, (∀ v ∈ V, y * v ∈ V) → ∀ n : ℕ, ∀ v ∈ V, y ^ n * v ∈ V := by
    intro y hy n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih => intro v hv; rw [pow_succ, mul_assoc]; exact ih _ (hy v hv)
  let F : Subfield E :=
    { carrier := {y | ∀ v ∈ V, y * v ∈ V}
      mul_mem' := fun {a b} ha hb v hv => by rw [mul_assoc]; exact ha _ (hb v hv)
      one_mem' := fun v hv => by simpa using hv
      add_mem' := fun {a b} ha hb v hv => by rw [add_mul]; exact V.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v hv => by simp
      neg_mem' := fun {a} ha v hv => by rw [neg_mul]; exact V.neg_mem (ha v hv)
      inv_mem' := fun a ha v hv => by
        rcases eq_or_ne a 0 with rfl | h0
        · simp
        have hfin : IsOfFinOrder (Units.mk0 a h0) := isOfFinOrder_of_finite _
        have hpos := hfin.orderOf_pos
        have h2 : a ^ (orderOf (Units.mk0 a h0) - 1) = a⁻¹ := by
          have h3 : a ^ orderOf (Units.mk0 a h0) = 1 := by
            have h4 := congrArg Units.val (pow_orderOf_eq_one (Units.mk0 a h0))
            rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h4
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel hpos, h3]
        rw [← h2]; exact hpow a ha _ v hv }
  let W : Submodule F E :=
    { V with smul_mem' := fun c v hv => c.2 v hv }
  let b := Module.Basis.ofVectorSpace F W
  have : CharP F p := inferInstance
  have : ExpChar F p := ExpChar.prime Fact.out
  let fr : F ≃+ F := (iterateFrobeniusEquiv F p t).toAddEquiv
  let φ : W ≃+ W :=
    (b.repr.toAddEquiv.trans (Finsupp.mapRange.addEquiv fr)).trans b.repr.symm.toAddEquiv
  have hφ : ∀ (c : F) (w : W), φ (c • w) = c ^ (p ^ t) • φ w := by
    intro c w
    apply b.repr.injective
    ext i
    have h5 : ∀ x : F, iterateFrobenius F p t x = x ^ p ^ t := fun x => iterateFrobenius_def p t x
    simp [φ, fr, h5, mul_pow]
  refine ⟨(φ.toAddMonoidHom : W →+ W), φ.injective, ?_⟩
  intro y hy v
  have := congrArg Subtype.val (hφ ⟨y, hy⟩ v)
  exact this

theorem exists_idem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (hp : Function.Injective p) (E : ι → Type*) [∀ i, Field (E i)] [∀ i, CharP (E i) (p i)]
    (i : ι) : ∃ n : ℕ, ∀ j, (n : E j) = if j = i then 1 else 0 := by
  refine ⟨(∏ j ∈ Finset.univ.erase i, p j) ^ (p i - 1), fun j => ?_⟩
  have hpi : (p i).Prime := Fact.out
  split_ifs with h
  · subst h
    have hne : ((∏ k ∈ Finset.univ.erase j, p k : ℕ) : ZMod (p j)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Prime.dvd_finsetProd_iff hpi.prime]
      rintro ⟨k, hk, hd⟩
      have := (Nat.prime_dvd_prime_iff_eq hpi Fact.out).mp hd
      exact (Finset.ne_of_mem_erase hk) (hp this.symm)
    have h2 := ZMod.pow_card_sub_one_eq_one hne
    have h3 := congrArg (ZMod.castHom (dvd_refl (p j)) (E j)) h2
    rw [map_pow, map_natCast, map_one] at h3
    rw [Nat.cast_pow]; exact h3
  · rw [CharP.cast_eq_zero_iff (E j) (p j)]
    exact dvd_pow (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))
      (Nat.sub_ne_zero_of_lt hpi.one_lt)

/-- An additive subgroup of a product of fields of different characteristics is a product. -/
theorem single_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (hp : Function.Injective p) (E : ι → Type*) [∀ i, Field (E i)] [∀ i, CharP (E i) (p i)]
    (V : AddSubgroup (∀ i, E i)) {v : ∀ i, E i} (hv : v ∈ V) (i : ι) :
    Pi.single i (v i) ∈ V := by
  obtain ⟨n, hn⟩ := exists_idem p hp E i
  have : Pi.single i (v i) = n • v := by
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, hn j]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  rw [this]; exact V.nsmul_mem hv n

theorem flex_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (hp : Function.Injective p) (E : ι → Type*) [∀ i, Field (E i)] [∀ i, Finite (E i)]
    [∀ i, CharP (E i) (p i)] (V : AddSubgroup (∀ i, E i)) (t : ι → ℕ) :
    ∃ φ : V →+ V, Function.Injective φ ∧ ∀ (y : ∀ i, E i) (hy : ∀ v ∈ V, y * v ∈ V) (v : V) (i : ι),
      (φ ⟨y * v, hy v v.2⟩ : ∀ i, E i) i = y i ^ (p i ^ t i) * (φ v : ∀ i, E i) i := by
  let U : ∀ i, AddSubgroup (E i) := fun i => V.comap (AddMonoidHom.single E i)
  have hU : ∀ v ∈ V, ∀ i, v i ∈ U i := fun v hv i => single_mem p hp E V hv i
  choose f hf1 hf2 using fun i => flex_one (p := p i) (U i) (t i)
  have hmem : ∀ v : V, (fun i => (f i ⟨v.1 i, hU v v.2 i⟩ : E i)) ∈ V := by
    intro v
    rw [← Finset.univ_sum_single (fun i => (f i ⟨v.1 i, hU v v.2 i⟩ : E i))]
    exact V.sum_mem fun i _ => (f i ⟨v.1 i, hU v v.2 i⟩).2
  refine ⟨AddMonoidHom.mk' (fun v => ⟨_, hmem v⟩) ?_, ?_, ?_⟩
  · intro v w
    apply Subtype.ext
    funext i
    have : (⟨(v + w).1 i, hU _ (v + w).2 i⟩ : U i) =
      ⟨v.1 i, hU v v.2 i⟩ + ⟨w.1 i, hU w w.2 i⟩ := rfl
    simp only [this, map_add]
    rfl
  · intro v w h
    apply Subtype.ext
    funext i
    have h2 := congrFun (congrArg Subtype.val h) i
    exact congrArg Subtype.val (hf1 i (Subtype.ext h2))
  · intro y hy v i
    have hyi : ∀ x ∈ U i, y i * x ∈ U i := by
      intro x hx
      have h3 := hy _ hx
      have h4 : y * (AddMonoidHom.single E i x) = AddMonoidHom.single E i (y i * x) := by
        funext j
        rcases eq_or_ne j i with rfl | h
        · simp
        · simp [h]
      rw [h4] at h3; exact h3
    exact hf2 i (y i) hyi ⟨v.1 i, hU v v.2 i⟩

end ABSCEN
