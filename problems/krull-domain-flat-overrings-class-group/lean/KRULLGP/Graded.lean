import KRULLGP.Defs

/-! The degree-zero part `R = T_0` of a suitable graded domain `T`: height-one primes, discrete valuation rings. -/

universe u

namespace KRULLGP

/-- What the limit ring `T` of the construction provides. `H n` = homogeneous elements of degree `n`. -/
structure Cox (k T : Type u) [Field k] [CommRing T] [IsDomain T] [Algebra k T] where
  H : ℤ → AddSubgroup T
  alg_mem : ∀ a : k, algebraMap k T a ∈ H 0
  mul_mem : ∀ {m n a b}, a ∈ H m → b ∈ H n → a * b ∈ H (m + n)
  deg_unique : ∀ {m n a}, a ∈ H m → a ∈ H n → a ≠ 0 → m = n
  factor : ∀ {n a b}, a * b ∈ H n → a * b ≠ 0 → ∃ m, a ∈ H m
  N : Ideal T
  P : Ideal T
  hN : N.IsPrime
  hP : P.IsPrime
  neg_mem : ∀ {n a}, n < 0 → a ∈ H n → a ∈ N
  pos_mem : ∀ {n a}, 0 < n → a ∈ H n → a ∈ P
  primes : ∀ {n z}, z ∈ H n → z ≠ 0 → ∃ s : Multiset T, (∀ p ∈ s, Prime p) ∧ Associated s.prod z
  good_N : ∀ {n p}, Prime p → p ∈ H n → 0 ≤ n → p ∉ N
  good_P : ∀ {n p}, Prime p → p ∈ H n → n ≤ 0 → p ∉ P
  avoid : ∀ {m p}, Prime p → p ∈ H m → ∀ n, ∃ w ∈ H n, ¬ p ∣ w
  deg_one : ∃ p ∈ H 1, Prime p

namespace Cox
variable {k T : Type u} [Field k] [CommRing T] [IsDomain T] [Algebra k T] (D : Cox k T)

theorem one_mem : (1 : T) ∈ D.H 0 := by simpa using D.alg_mem 1

theorem pow_mem {n : ℤ} {a : T} (h : a ∈ D.H n) (m : ℕ) : a ^ m ∈ D.H (m * n) := by
  induction m with
  | zero => simpa using D.one_mem
  | succ m ih => rw [pow_succ]; have := D.mul_mem ih h; rwa [show (m : ℤ) * n + n = ((m + 1 : ℕ) : ℤ) * n by push_cast; ring] at this

theorem factor' {n : ℤ} {a b : T} (h : a * b ∈ D.H n) (h0 : a * b ≠ 0) : ∃ m, b ∈ D.H m :=
  D.factor (by rwa [mul_comm]) (by rwa [mul_comm])

/-- Homogeneous quotients. -/
theorem div_mem {m n : ℤ} {a b : T} (ha : a ∈ D.H m) (h0 : a ≠ 0) (h : a * b ∈ D.H (m + n)) :
    b ∈ D.H n := by
  by_cases hb : b = 0
  · rw [hb]; exact zero_mem _
  obtain ⟨l, hl⟩ := D.factor' h (mul_ne_zero h0 hb)
  have := D.deg_unique (D.mul_mem ha hl) h (mul_ne_zero h0 hb)
  obtain rfl : l = n := by omega
  exact hl

/-- The ring `R = T_0`. -/
def R : Subalgebra k T where
  carrier := D.H 0
  mul_mem' h h' := by simpa using D.mul_mem h h'
  add_mem' h h' := add_mem h h'
  algebraMap_mem' := D.alg_mem

theorem mem_R {t : T} : t ∈ D.R ↔ t ∈ D.H 0 := Iff.rfl

/-- Homogeneous primes. -/
def HP (p : T) : Prop := Prime p ∧ ∃ n, p ∈ D.H n

/-- The trace on `R` of the ideal `πT`. -/
def pp (p : T) : Ideal D.R := (Ideal.span {p}).comap (algebraMap D.R T)

theorem mem_pp {p : T} {r : D.R} : r ∈ D.pp p ↔ p ∣ (r : T) := by
  change algebraMap D.R T r ∈ Ideal.span {p} ↔ _
  rw [Ideal.mem_span_singleton]; rfl

variable {D}
theorem HP.pp_prime {p : T} (h : D.HP p) : (D.pp p).IsPrime := by
  have := (Ideal.span_singleton_prime h.1.ne_zero).2 h.1
  exact Ideal.comap_isPrime _ _

variable (D)
theorem primes' {n : ℤ} {z : T} (hz : z ∈ D.H n) (h0 : z ≠ 0) :
    ∃ s : Multiset T, (∀ p ∈ s, D.HP p) ∧ Associated s.prod z := by
  obtain ⟨s, hs, ha⟩ := D.primes hz h0
  refine ⟨s, fun p hp => ⟨hs p hp, ?_⟩, ha⟩
  obtain ⟨c, hc⟩ := (Multiset.dvd_prod hp).trans ha.dvd
  subst hc
  exact D.factor hz h0

theorem finiteMult {p z : T} (hp : Prime p) {n : ℤ} (hz : z ∈ D.H n) (h0 : z ≠ 0) :
    FiniteMultiplicity p z := by
  obtain ⟨s, hs, ha⟩ := D.primes hz h0
  have : FiniteMultiplicity p s.prod := by
    clear ha
    induction s using Multiset.induction with
    | empty => exact ⟨0, fun h => hp.not_isUnit (isUnit_of_dvd_one (by simpa using h))⟩
    | cons q s ih =>
      rw [Multiset.prod_cons]
      refine Prime.finiteMultiplicity_mul hp ?_ (ih fun p hp => hs p (Multiset.mem_cons_of_mem hp))
      refine ⟨1, fun ⟨c, hc⟩ => ?_⟩
      have hq := (hs q (Multiset.mem_cons_self _ _)).irreducible
      rcases hq.isUnit_or_isUnit (show q = p * (p * c) by rw [hc]; ring) with h | h
      · exact hp.not_isUnit h
      · exact hp.not_isUnit (isUnit_of_mul_isUnit_left h)
  obtain ⟨m, hm⟩ := this
  exact ⟨m, fun h => hm (h.trans ha.symm.dvd)⟩


variable {D}
/-- A uniformizer of `R` at `π`. -/
theorem HP.unif {p : T} (h : D.HP p) : ∃ ϖ : D.R, ∃ w n, (ϖ : T) = p * w ∧ ¬ p ∣ w ∧ p ∈ D.H n ∧ w ∈ D.H (-n) := by
  obtain ⟨hp, n, hn⟩ := h
  obtain ⟨w, hw, hd⟩ := D.avoid hp hn (-n)
  exact ⟨⟨p * w, by have := D.mul_mem hn hw; rwa [add_neg_cancel] at this⟩, w, n, rfl, hd, hn, hw⟩

/-- Writing elements of `R` as unit times power of the uniformizer, up to denominators outside `pp π`. -/
theorem HP.normal {p : T} (h : D.HP p) {ϖ : D.R} {w : T} {n : ℤ} (hϖ : (ϖ : T) = p * w) (hw : ¬ p ∣ w)
    (hn : p ∈ D.H n) (hwn : w ∈ D.H (-n)) {r : D.R} {m : ℕ} {g : T} (hr : (r : T) = p ^ m * g)
    (hg : ¬ p ∣ g) : ∃ s ∉ D.pp p, ∃ s' ∉ D.pp p, r * s = ϖ ^ m * s' := by
  have hp := h.1
  have hgm : g ∈ D.H (m * (-n)) := by
    refine D.div_mem (D.pow_mem hn m) (pow_ne_zero _ hp.ne_zero) ?_
    rw [← hr, show (m : ℤ) * n + m * (-n) = 0 by ring]; exact r.2
  obtain ⟨v, hv, hvd⟩ := D.avoid hp hn (m * n)
  have hwm : ¬ p ∣ w ^ m := fun h => hw (hp.dvd_of_dvd_pow h)
  refine ⟨⟨w ^ m * v, ?_⟩, ?_, ⟨g * v, ?_⟩, ?_, ?_⟩
  · have := D.mul_mem (D.pow_mem hwn m) hv
    rw [mem_R]; convert this using 2; ring
  · rw [mem_pp]; exact fun h => (hp.dvd_or_dvd h).elim hwm hvd
  · have := D.mul_mem hgm hv
    rw [mem_R]; convert this using 2; ring
  · rw [mem_pp]; exact fun h => (hp.dvd_or_dvd h).elim hg hvd
  · apply Subtype.ext
    change (r : T) * (w ^ m * v) = (ϖ : T) ^ m * (g * v)
    rw [hr, hϖ]; ring

theorem exists_pow_mul {p : T} (hp : Prime p) {r : D.R} (h0 : r ≠ 0) :
    ∃ m g, (r : T) = p ^ m * g ∧ ¬ p ∣ g := by
  have h0' : (r : T) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨g, hg, hd⟩ := (D.finiteMult hp r.2 h0').exists_eq_pow_mul_and_not_dvd
  exact ⟨_, g, hg, hd⟩

section dvr
variable {p : T} (h : D.HP p) [hP : (D.pp p).IsPrime]
include h

local notation "Rp" => Localization.AtPrime (D.pp p)

theorem HP.exists_unif : ∃ ϖ : D.R, Irreducible (algebraMap D.R Rp ϖ) ∧
    ∀ (r : D.R) (m : ℕ) (g : T), (r : T) = p ^ m * g → ¬ p ∣ g →
      ∃ v : (Rp)ˣ, algebraMap D.R Rp r = v * algebraMap D.R Rp ϖ ^ m := by
  obtain ⟨ϖ, w, n, hϖ, hw, hn, hwn⟩ := h.unif
  have hu : ∀ s ∉ D.pp p, IsUnit (algebraMap D.R Rp s) := fun s hs =>
    IsLocalization.map_units (M := (D.pp p).primeCompl) Rp ⟨s, hs⟩
  have key : ∀ (r : D.R) (m : ℕ) (g : T), (r : T) = p ^ m * g → ¬ p ∣ g →
      ∃ v : (Rp)ˣ, algebraMap D.R Rp r = v * algebraMap D.R Rp ϖ ^ m := by
    intro r m g hr hg
    obtain ⟨s, hs, s', hs', e⟩ := h.normal hϖ hw hn hwn hr hg
    obtain ⟨a, ha⟩ := hu s hs
    obtain ⟨b, hb⟩ := hu s' hs'
    refine ⟨b * a⁻¹, ?_⟩
    have := congrArg (algebraMap D.R Rp) e
    rw [map_mul, map_mul, map_pow, ← ha, ← hb] at this
    rw [Units.val_mul, mul_right_comm, mul_comm (b : Rp), ← this, mul_assoc, Units.mul_inv, mul_one]
  have hmem : ϖ ∈ D.pp p := by rw [mem_pp, hϖ]; exact dvd_mul_right _ _
  have h0 : ϖ ≠ 0 := by
    intro h0
    have : p * w = 0 := by rw [← hϖ, h0]; rfl
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h.1.ne_zero h1
    · exact hw (h1 ▸ dvd_zero _)
  refine ⟨ϖ, ?_, key⟩
  have hnu : ¬ IsUnit (algebraMap D.R Rp ϖ) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff Rp (D.pp p)]
    exact fun h => h hmem
  have inj := IsLocalization.injective Rp (D.pp p).primeCompl_le_nonZeroDivisors
  have hne : algebraMap D.R Rp ϖ ≠ 0 := fun h => h0 (inj (by simpa using h))
  -- every nonzero element of `Rp` is a unit times a power of the uniformizer
  have all : ∀ z : Rp, z ≠ 0 → ∃ (v : (Rp)ˣ) (m : ℕ), z = v * algebraMap D.R Rp ϖ ^ m := by
    intro z hz
    obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (D.pp p).primeCompl z
    have hr : r ≠ 0 := by
      rintro rfl
      rw [map_zero] at e
      exact (mul_ne_zero hz (hu s s.2).ne_zero) e
    obtain ⟨m, g, hg, hd⟩ := exists_pow_mul h.1 hr
    obtain ⟨v, hv⟩ := key r m g hg hd
    obtain ⟨a, ha⟩ := hu s s.2
    refine ⟨v * a⁻¹, m, ?_⟩
    simp only at e
    rw [hv, ← ha] at e
    rw [Units.val_mul, mul_right_comm, ← e, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha : a ≠ 0 := by rintro rfl; exact hne (by rw [hab, zero_mul])
  have hb : b ≠ 0 := by rintro rfl; exact hne (by rw [hab, mul_zero])
  obtain ⟨v, m, rfl⟩ := all a ha
  obtain ⟨v', m', rfl⟩ := all b hb
  rcases m with _ | m
  · left; simp
  rcases m' with _ | m'
  · right; simp
  exfalso
  apply hnu
  have e : algebraMap D.R Rp ϖ * 1 = algebraMap D.R Rp ϖ *
      (algebraMap D.R Rp ϖ * (v * v' * algebraMap D.R Rp ϖ ^ m * algebraMap D.R Rp ϖ ^ m')) := by
    rw [mul_one]; nth_rewrite 1 [hab]; ring
  exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hne e).symm

theorem HP.dvr : IsDiscreteValuationRing Rp := by
  obtain ⟨ϖ, hi, key⟩ := h.exists_unif
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨_, hi, fun {z} hz => ?_⟩
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (D.pp p).primeCompl z
  have hs : IsUnit (algebraMap D.R Rp s) := IsLocalization.map_units (M := (D.pp p).primeCompl) Rp s
  have hr : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact (mul_ne_zero hz hs.ne_zero) e
  obtain ⟨m, g, hg, hd⟩ := exists_pow_mul h.1 hr
  obtain ⟨v, hv⟩ := key r m g hg hd
  refine ⟨m, ?_⟩
  have h1 : Associated (algebraMap D.R Rp ϖ ^ m) (algebraMap D.R Rp r) :=
    ⟨v, by rw [hv, mul_comm]⟩
  have h2 : Associated z (algebraMap D.R Rp r) := by
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, by rw [ha]; exact e⟩
  exact h1.trans h2.symm

theorem HP.addVal [IsDiscreteValuationRing Rp] (r : D.R) (m : ℕ) (g : T) (hr : (r : T) = p ^ m * g)
    (hg : ¬ p ∣ g) : IsDiscreteValuationRing.addVal Rp (algebraMap D.R Rp r) = m := by
  obtain ⟨ϖ, hi, key⟩ := h.exists_unif
  obtain ⟨v, hv⟩ := key r m g hr hg
  exact IsDiscreteValuationRing.addVal_def _ v hi m hv

end dvr

theorem HP.height {p : T} (h : D.HP p) : (D.pp p).height = 1 := by
  have := h.pp_prime
  have := h.dvr
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (D.pp p) (Localization.AtPrime (D.pp p))
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)] at h1
  exact_mod_cast h1.symm

end Cox
end KRULLGP
