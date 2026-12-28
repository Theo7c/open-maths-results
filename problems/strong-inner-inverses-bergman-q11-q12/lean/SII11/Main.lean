import SII11.Ring

/-! # SII11: final theorems -/

namespace SII11
open Filter

/-! ### Bergman's Lemma 1 (cited in the paper, proved here) -/

theorem bergmanLemma1 : BergmanLemma1 := by
  intro R _ x y
  constructor
  · intro h
    have hA : ∀ i j, i ≤ j → x ^ i * y ^ j * x ^ j = y ^ (j - i) * x ^ j := by
      intro i
      induction i with
      | zero => intro j _; simp
      | succ i ih =>
        intro j hj
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have h1 := (h (j + 1) (by omega)).1
        simp only [RelA, Nat.add_sub_cancel] at h1
        calc x ^ (i + 1) * y ^ (j + 1) * x ^ (j + 1)
            = x ^ i * (x * y ^ (j + 1) * x ^ (j + 1)) := by rw [pow_succ x i]; noncomm_ring
          _ = (x ^ i * y ^ j * x ^ j) * x := by rw [h1, pow_succ x j]; noncomm_ring
          _ = y ^ (j + 1 - (i + 1)) * x ^ (j + 1) := by
            rw [ih j (by omega), pow_succ x j, mul_assoc]; congr 2; omega
    have hB : ∀ m j, m ≤ j → y ^ j * x ^ j * y ^ m = y ^ j * x ^ (j - m) := by
      intro m
      induction m with
      | zero => intro j _; simp
      | succ m ih =>
        intro j hj
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have h1 := (h (j + 1) (by omega)).2
        simp only [RelB, Nat.add_sub_cancel] at h1
        calc y ^ (j + 1) * x ^ (j + 1) * y ^ (m + 1)
            = (y ^ (j + 1) * x ^ (j + 1) * y) * y ^ m := by rw [pow_succ' y m]; noncomm_ring
          _ = y * (y ^ j * x ^ j * y ^ m) := by rw [h1, pow_succ' y j]; noncomm_ring
          _ = y ^ (j + 1) * x ^ (j + 1 - (m + 1)) := by
            rw [ih j (by omega), pow_succ' y j, mul_assoc]; congr 3; omega
    intro i j k hi hk
    have h1 := hB (j - k) j (by omega)
    rw [show j - (j - k) = k by omega] at h1
    rw [← hA i j hi, mul_assoc, ← h1]; noncomm_ring
  · intro h j hj
    constructor
    · simpa [RelA] using h 1 j j hj le_rfl
    · have := h 0 j (j - 1) (by omega) (by omega)
      simp only [pow_zero, one_mul, Nat.sub_zero, show j - (j - 1) = 1 by omega, pow_one] at this
      exact this.symm

/-- Instance (1) of the paper. -/
theorem IsStrongInnerInverse.one {R : Type*} [Ring R] {x y : R} (h : IsStrongInnerInverse x y) :
    x * y * x = x := by
  have := (h 1 le_rfl).1
  rw [RelA, pow_one, pow_one, Nat.sub_self, pow_zero, one_mul] at this
  exact this

/-- Instance (2) of the paper. -/
theorem IsStrongInnerInverse.two {R : Type*} [Ring R] {x y : R} (h : IsStrongInnerInverse x y) :
    ∀ j : ℕ, 1 ≤ j → x ^ (j - 1) * y ^ j * x ^ j = y * x ^ j := by
  intro j hj
  have := (bergmanLemma1 R x y).1 h (j - 1) j j (by omega) le_rfl
  simpa [show j - (j - 1) = 1 by omega] using this

/-! ### Theorem 2 -/

theorem relA_equiv {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (x y : R) (j : ℕ) :
    RelA (f x) (f y) j ↔ RelA x y j := by
  unfold RelA; rw [← f.injective.eq_iff]; simp

theorem relB_equiv {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (x y : R) (j : ℕ) :
    RelB (f x) (f y) j ↔ RelB x y j := by
  unfold RelB; rw [← f.injective.eq_iff]; simp

/-- A block in which exactly `ρ` fails. -/
theorem exists_block (K : Type*) [Field K] (ρ : Rel) : ∃ (k : ℕ) (_ : 1 ≤ k)
    (x y : Matrix (Fin k) (Fin k) K), ∀ τ : Rel, τ.Holds x y ↔ τ ≠ ρ := by
  have key : ∀ p q : ℕ, 1 ≤ q → (∀ τ : Rel, τ.Holds (pm K (xf p q)) (pm K (yf p q)) ↔ τ ≠ ρ) →
      ∃ (k : ℕ) (_ : 1 ≤ k) (x y : Matrix (Fin k) (Fin k) K), ∀ τ : Rel,
        τ.Holds x y ↔ τ ≠ ρ := by
    intro p q _ h
    let e := Matrix.reindexRingEquiv K (Fintype.equivFin (Bas p q))
    refine ⟨Fintype.card (Bas p q), by simp; omega, e (pm K (xf p q)), e (pm K (yf p q)),
      fun τ => ?_⟩
    rw [← h τ]
    rcases τ with j | j
    · exact relA_equiv e _ _ _
    · exact relB_equiv e _ _ _
  rcases ρ with j | j
  · obtain ⟨j, hj⟩ := j
    refine key (j - 1) j hj fun τ => ?_
    rcases τ with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine (lemma1A K hi).trans (not_congr ?_)
      constructor
      · intro h; exact congrArg Rel.A (PNat.eq (show i = j by omega))
      · intro h
        have : i = j := congrArg PNat.val (Rel.A.inj h)
        omega
    · refine iff_of_true ((lemma1B K hj hi).2 (by omega)) (by simp)
  · obtain ⟨j, hj⟩ := j
    by_cases h1 : j = 1
    · subst h1
      refine ⟨1, le_rfl, 0, 1, fun τ => ?_⟩
      rcases τ with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine iff_of_true ?_ (by simp)
        have : i ≠ 0 := by omega
        simp [Rel.Holds, RelA, this]
      · by_cases h2 : i = 1
        · subst h2
          refine iff_of_false ?_ (by simp)
          simp [Rel.Holds, RelB]
        · refine iff_of_true ?_ (fun h => h2 (congrArg PNat.val (Rel.B.inj h)))
          have h3 : i ≠ 0 := by omega
          have h4 : i - 1 ≠ 0 := by omega
          simp [Rel.Holds, RelB, h3, h4]
    · refine key j (j - 1) (by omega) fun τ => ?_
      rcases τ with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine iff_of_true ((lemma1A K hi).2 (by omega)) (by simp)
      · refine (lemma1B K (by omega) hi).trans (not_congr ?_)
        constructor
        · intro h; exact congrArg Rel.B (PNat.eq (show i = j by omega))
        · intro h
          have : i = j := congrArg PNat.val (Rel.B.inj h)
          omega

theorem holds_pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] (x y : ∀ i, A i) (ρ : Rel) :
    ρ.Holds x y ↔ ∀ i, ρ.Holds (x i) (y i) := by
  rcases ρ with j | j
  · exact funext_iff
  · exact funext_iff

theorem theorem2 : Theorem2 := by
  intro K _ S
  choose k hk x y h using exists_block K
  -- an extra block `K` with `x = y = 0` keeps the product nonempty
  refine ⟨Option {ρ : Rel // ρ ∉ S}, ⟨none⟩, fun i => i.elim 1 fun ρ => k ρ.1, ?_, ?_⟩
  · rintro (_ | ρ)
    · exact le_rfl
    · exact hk _
  · let X : ∀ i : Option {ρ : Rel // ρ ∉ S}, Matrix (Fin (i.elim 1 fun ρ => k ρ.1))
        (Fin (i.elim 1 fun ρ => k ρ.1)) K := fun i => match i with
      | none => (0 : Matrix (Fin 1) (Fin 1) K)
      | some ρ => x ρ.1
    let Y : ∀ i : Option {ρ : Rel // ρ ∉ S}, Matrix (Fin (i.elim 1 fun ρ => k ρ.1))
        (Fin (i.elim 1 fun ρ => k ρ.1)) K := fun i => match i with
      | none => (0 : Matrix (Fin 1) (Fin 1) K)
      | some ρ => y ρ.1
    refine ⟨X, Y, fun τ => ?_⟩
    rw [holds_pi]
    constructor
    · intro hτ
      by_contra hS
      exact (h τ τ).1 (hτ (some ⟨τ, hS⟩)) rfl
    · rintro hS (_ | ρ)
      · change τ.Holds (0 : Matrix (Fin 1) (Fin 1) K) 0
        rcases τ with j | j
        · have := j.ne_zero
          simp [Rel.Holds, RelA, this]
        · have := j.ne_zero
          simp [Rel.Holds, RelB, this]
      · exact (h ρ.1 τ).2 fun e => ρ.2 (e ▸ hS)

/-- Remark after Theorem 2: the products of matrix rings used are regular. -/
theorem isRegular_piMatrix (K : Type*) [Field K] {ι : Type*} (k : ι → ℕ) :
    IsRegular (∀ i, Matrix (Fin (k i)) (Fin (k i)) K) :=
  isRegular_pi fun _ => isRegular_matrix K _

/-! ### Theorem 1 -/
section T1
variable (F : Type*) [Field F]

/-- The central idempotent supported on the blocks with `min (p, q) ≤ j`. -/
def EE (j : ℕ) : Q F := fun n => if min n.1 n.2 < j then 1 else 0

/-- A strong inner inverse of `x` on those blocks, `0` elsewhere. -/
noncomputable def ZZ (j : ℕ) : Q F := fun n =>
  if min n.1 n.2 < j then (lemma2 F (n.1 + 1) (n.2 + 1)).choose else 0

theorem min_ev (j : ℕ) : ∀ᶠ n in FF, ¬ min n.1 n.2 < j := by
  filter_upwards [ev_fst (W_gt j), ev_snd (W_gt j)] with n h1 h2
  omega

variable [Finite F]

theorem EE_mem (j : ℕ) : EE F j ∈ RR F :=
  mem_RR_of_ev ((min_ev j).mono fun n hn => by simp [EE, hn])
theorem ZZ_mem (j : ℕ) : ZZ F j ∈ RR F :=
  mem_RR_of_ev ((min_ev j).mono fun n hn => by simp only [ZZ, ite_eq_right hn])

omit [Finite F] in
/-- `x` has a strong inner inverse in every Pierce stalk of any subring containing the
relevant elements. -/
theorem stalks {R : Type*} [Ring R] (ψ : R →+* Q F) (hψ : Function.Injective ψ) (x y : R)
    (e z : ℕ → R) (hx : ψ x = XX F) (hy : ψ y = YY F) (he : ∀ j, ψ (e j) = EE F j)
    (hz : ∀ j, ψ (z j) = ZZ F j) : StalkwiseSII x := by
  have hs : ∀ i n, min n.1 n.2 < i → IsStrongInnerInverse (XX F n) (ZZ F i n) := by
    intro i n h
    simp only [ZZ, ite_eq_left h]
    exact (lemma2 F (n.1 + 1) (n.2 + 1)).choose_spec
  refine stalkwise x y e z ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; apply hψ
    rw [map_mul, he]; funext n
    by_cases h : min n.1 n.2 < j <;> simp only [EE, Pi.mul_apply, h] <;> simp
  · intro j
    rw [Semigroup.mem_center_iff]
    intro r; apply hψ
    rw [map_mul, map_mul, he]; funext n
    by_cases h : min n.1 n.2 < j <;> simp only [EE, Pi.mul_apply, h] <;> simp
  · intro j hj; apply hψ
    simp only [map_mul, map_sub, map_pow, map_one, map_zero, he, hx, hy]; funext n
    by_cases h : min n.1 n.2 < j
    · simp [EE, h]
    · have := (lemma1A (p := n.1 + 1) (q := n.2 + 1) F hj).2 (by omega)
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      rw [show XX F n * YY F n ^ j * XX F n ^ j = YY F n ^ (j - 1) * XX F n ^ j from this]
      simp
  · intro j hj; apply hψ
    simp only [map_mul, map_sub, map_pow, map_one, map_zero, he, hx, hy]; funext n
    by_cases h : min n.1 n.2 < j
    · simp [EE, h]
    · have := (lemma1B (p := n.1 + 1) (q := n.2 + 1) F (by omega) hj).2 (by omega)
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      rw [show YY F n ^ j * XX F n ^ j * YY F n = YY F n ^ j * XX F n ^ (j - 1) from this]
      simp
  · intro i j hj; apply hψ
    simp only [map_mul, map_sub, map_pow, map_zero, he, hx, hz]; funext n
    by_cases h : min n.1 n.2 < i
    · have := (hs i n h j hj).1
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      rw [show XX F n * ZZ F i n ^ j * XX F n ^ j = ZZ F i n ^ (j - 1) * XX F n ^ j from this]
      simp
    · simp [EE, h]
  · intro i j hj; apply hψ
    simp only [map_mul, map_sub, map_pow, map_zero, he, hx, hz]; funext n
    by_cases h : min n.1 n.2 < i
    · have := (hs i n h j hj).2
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      rw [show ZZ F i n ^ j * XX F n ^ j * ZZ F i n = ZZ F i n ^ j * XX F n ^ (j - 1) from this]
      simp
    · simp [EE, h]

end T1

theorem theorem1 : Theorem1 := by
  intro F _ _
  let x : RR F := ⟨XX F, XX_mem⟩
  let y : RR F := ⟨YY F, YY_mem⟩
  let e : ℕ → RR F := fun j => ⟨EE F j, EE_mem F j⟩
  let z : ℕ → RR F := fun j => ⟨ZZ F j, ZZ_mem F j⟩
  obtain ⟨S, hC, hS, hreg⟩ := exists_countable_regular (F := F) (RR_regular (F := F))
    (C := {x, y} ∪ (Set.range e ∪ Set.range z))
    (((Set.countable_singleton _).insert _).union
      ((Set.countable_range _).union (Set.countable_range _)))
  have hx : x ∈ S := hC (by simp)
  have hy : y ∈ S := hC (by simp)
  have he : ∀ j, e j ∈ S := fun j => hC (Or.inr (Or.inl ⟨j, rfl⟩))
  have hz : ∀ j, z j ∈ S := fun j => hC (Or.inr (Or.inr ⟨j, rfl⟩))
  let ψ : S →ₐ[F] Q F := (RR F).val.comp S.val
  have hψ : Function.Injective ψ := Subtype.val_injective.comp Subtype.val_injective
  let ρ : Q F ≃ₐ[F] ∀ n : ℕ × ℕ, Matrix (Fin (Fintype.card (Bas (n.1 + 1) (n.2 + 1))))
      (Fin (Fintype.card (Bas (n.1 + 1) (n.2 + 1)))) F :=
    AlgEquiv.piCongrRight fun n => Matrix.reindexAlgEquiv F F (Fintype.equivFin _)
  have hno : ¬ ∃ w : S, (⟨x, hx⟩ : S) * w * ⟨x, hx⟩ = ⟨x, hx⟩ ∧ ∀ j : ℕ, 1 ≤ j →
      (⟨x, hx⟩ : S) ^ (j - 1) * w ^ j * ⟨x, hx⟩ ^ j = w * ⟨x, hx⟩ ^ j := by
    rintro ⟨w, h1, h2⟩
    refine no_inverse (F := F) (w := ψ w) w.1.2 ?_ ?_
    · have := congrArg ψ h1
      rwa [map_mul, map_mul] at this
    · intro j hj
      have := congrArg ψ (h2 j hj)
      rwa [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow] at this
  refine ⟨S, inferInstance, inferInstance, ℕ × ℕ, _, ?_, ρ.toAlgHom.comp ψ, ⟨x, hx⟩,
    ρ.injective.comp hψ, hS, hreg, ?_, ?_, hno⟩
  · intro n; simp; omega
  · exact stalks F ψ.toRingHom hψ _ ⟨y, hy⟩ (fun j => ⟨e j, he j⟩) (fun j => ⟨z j, hz j⟩)
      rfl rfl (fun _ => rfl) (fun _ => rfl)
  · rintro ⟨w, hw⟩
    exact hno ⟨w, hw.one, hw.two⟩

#print axioms bergmanLemma1
#print axioms theorem1
#print axioms theorem2

end SII11
