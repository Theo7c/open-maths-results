import KRULLGP.Tower
import KRULLGP.Graded

/-! Lemma 2: the union `L` of the tower. Every homogeneous prime of `L` is good. -/

universe u

namespace KRULLGP
namespace Stg
variable {k : Type u} [Field k] (X : Stg k)

instance : DirectedSystem (fun n => (X.seq n).T) (fun m n h => X.F m n h) where
  map_self m x := by rw [F_self]; rfl
  map_map l m n h h' x := by rw [← F_comp X n m l h h']; rfl

/-- The union of the tower. -/
def L : Type u := DirectLimit (fun n => (X.seq n).T) X.F
noncomputable instance : CommRing X.L := inferInstanceAs (CommRing (DirectLimit (fun n => (X.seq n).T) X.F))

noncomputable def of (n : ℕ) : (X.seq n).T →+* X.L := DirectLimit.Ring.of (fun n => (X.seq n).T) X.F n

theorem of_F {m n : ℕ} (h : m ≤ n) (t) : X.of n (X.F m n h t) = X.of m t :=
  DirectLimit.Ring.of_f (f := X.F) h t

theorem of_inj (n : ℕ) : Function.Injective (X.of n) :=
  DirectLimit.mk_injective X.F (fun m n h => (X.F_nice m n h).inj) n

theorem ex (z : X.L) : ∃ n t, X.of n t = z := by
  obtain ⟨n, t, h⟩ := DirectLimit.exists_eq_mk X.F z
  exact ⟨n, t, h.symm⟩

theorem ex_ge (z : X.L) (m : ℕ) : ∃ n, m ≤ n ∧ ∃ t, X.of n t = z := by
  obtain ⟨n, t, h⟩ := X.ex z
  exact ⟨max m n, le_max_left _ _, X.F n _ (le_max_right _ _) t, by rw [of_F, h]⟩

theorem ex2 (z w : X.L) (m : ℕ) : ∃ n, m ≤ n ∧ ∃ t s, X.of n t = z ∧ X.of n s = w := by
  obtain ⟨n, hn, t, h⟩ := X.ex_ge z m
  obtain ⟨l, hl, s, h'⟩ := X.ex_ge w n
  exact ⟨l, hn.trans hl, X.F n l hl t, s, by rw [of_F, h], h'⟩

instance : IsDomain X.L := by
  have : Nontrivial X.L := (X.of_inj 0).nontrivial
  have : NoZeroDivisors X.L := ⟨fun {a b} h => by
    obtain ⟨n, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    rw [← map_mul, ← map_zero (X.of n)] at h
    rcases mul_eq_zero.1 (X.of_inj n h) with h | h
    · left; rw [h, map_zero]
    · right; rw [h, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _

/-- A property of elements that the transition maps respect can be tested at any stage. -/
theorem rep_iff {Q : ∀ n, (X.seq n).T → Prop}
    (hQ : ∀ m n h t, Q n (X.F m n h t) ↔ Q m t) (m : ℕ) (t) :
    (∃ m' t', X.of m' t' = X.of m t ∧ Q m' t') ↔ Q m t := by
  constructor
  · rintro ⟨m', t', h, hq⟩
    rw [← X.of_F (le_max_left m m'), ← X.of_F (le_max_right m m')] at h
    have := X.of_inj _ h
    rwa [← hQ _ _ (le_max_left m m') t, ← this, hQ]
  · exact fun h => ⟨m, t, rfl, h⟩

/-- Homogeneous elements of `L`. -/
def IsH (n : ℤ) (z : X.L) : Prop := ∃ m t, X.of m t = z ∧ (X.seq m).G.Hm n t
theorem isH_of (n : ℤ) (m : ℕ) (t) : X.IsH n (X.of m t) ↔ (X.seq m).G.Hm n t :=
  X.rep_iff (Q := fun m t => (X.seq m).G.Hm n t) (fun m m' h t => (X.F_nice m m' h).hm n t) m t

def IsN (z : X.L) : Prop := ∃ m t, X.of m t = z ∧ t ∈ (X.seq m).G.N
theorem isN_of (m : ℕ) (t) : X.IsN (X.of m t) ↔ t ∈ (X.seq m).G.N :=
  X.rep_iff (Q := fun m t => t ∈ (X.seq m).G.N) (fun m m' h t => (X.F_nice m m' h).hN t) m t
def IsP (z : X.L) : Prop := ∃ m t, X.of m t = z ∧ t ∈ (X.seq m).G.P
theorem isP_of (m : ℕ) (t) : X.IsP (X.of m t) ↔ t ∈ (X.seq m).G.P :=
  X.rep_iff (Q := fun m t => t ∈ (X.seq m).G.P) (fun m m' h t => (X.F_nice m m' h).hP t) m t

def LH (n : ℤ) : AddSubgroup X.L where
  carrier := {z | X.IsH n z}
  zero_mem' := by
    change X.IsH n 0
    rw [← map_zero (X.of 0), isH_of]; exact GS.Hm.zero _ n
  add_mem' {a b} ha hb := by
    obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    change X.IsH n _ at ha hb ⊢
    rw [isH_of] at ha hb
    rw [← map_add, isH_of]; exact ha.add hb
  neg_mem' {a} ha := by
    obtain ⟨m, t, rfl⟩ := X.ex a
    change X.IsH n _ at ha ⊢
    rw [isH_of] at ha
    rw [← map_neg, isH_of]; exact ha.neg

def LN : Ideal X.L where
  carrier := {z | X.IsN z}
  zero_mem' := by
    change X.IsN 0
    rw [← map_zero (X.of 0), isN_of]; exact zero_mem _
  add_mem' {a b} ha hb := by
    obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    change X.IsN _ at ha hb ⊢
    rw [isN_of] at ha hb
    rw [← map_add, isN_of]; exact add_mem ha hb
  smul_mem' a b hb := by
    obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    change X.IsN _ at hb ⊢
    rw [isN_of] at hb
    rw [smul_eq_mul, ← map_mul, isN_of]; exact Ideal.mul_mem_left _ _ hb

def LP : Ideal X.L where
  carrier := {z | X.IsP z}
  zero_mem' := by
    change X.IsP 0
    rw [← map_zero (X.of 0), isP_of]; exact zero_mem _
  add_mem' {a b} ha hb := by
    obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    change X.IsP _ at ha hb ⊢
    rw [isP_of] at ha hb
    rw [← map_add, isP_of]; exact add_mem ha hb
  smul_mem' a b hb := by
    obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    change X.IsP _ at hb ⊢
    rw [isP_of] at hb
    rw [smul_eq_mul, ← map_mul, isP_of]; exact Ideal.mul_mem_left _ _ hb

theorem mem_LH (n : ℤ) (m : ℕ) (t) : X.of m t ∈ X.LH n ↔ (X.seq m).G.Hm n t := X.isH_of n m t
theorem mem_LN (m : ℕ) (t) : X.of m t ∈ X.LN ↔ t ∈ (X.seq m).G.N := X.isN_of m t
theorem mem_LP (m : ℕ) (t) : X.of m t ∈ X.LP ↔ t ∈ (X.seq m).G.P := X.isP_of m t

theorem LN_prime : X.LN.IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · rw [Ideal.eq_top_iff_one, ← map_one (X.of 0), mem_LN] at h
    exact (X.seq 0).G.hN.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    rw [← map_mul, mem_LN] at h
    rw [mem_LN, mem_LN]; exact (X.seq m).G.hN.mem_or_mem h
theorem LP_prime : X.LP.IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · rw [Ideal.eq_top_iff_one, ← map_one (X.of 0), mem_LP] at h
    exact (X.seq 0).G.hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · obtain ⟨m, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
    rw [← map_mul, mem_LP] at h
    rw [mem_LP, mem_LP]; exact (X.seq m).G.hP.mem_or_mem h

theorem dvd_of (m : ℕ) (a b) (h : X.of m a ∣ X.of m b) : a ∣ b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, hn, t, rfl⟩ := X.ex_ge c m
  rw [← X.of_F hn, ← X.of_F hn, ← map_mul] at hc
  exact (X.F_nice m n hn).dvd a b ⟨t, X.of_inj n hc⟩

/-- Good primes stay prime in the union. -/
theorem good_prime (m : ℕ) (p) (hp : (X.seq m).Good p) : Prime (X.of m p) := by
  refine ⟨fun h => hp.1.1.ne_zero (X.of_inj m (by rw [h, map_zero])), fun h => ?_, fun a b h => ?_⟩
  · refine hp.1.1.not_isUnit (isUnit_of_dvd_one (X.dvd_of m p 1 ?_))
    rw [map_one]; exact h.dvd
  · obtain ⟨c, hc⟩ := h
    obtain ⟨n, hn, t, s, rfl, rfl⟩ := X.ex2 a b m
    obtain ⟨l, hl, r, rfl⟩ := X.ex_ge c n
    have h1 := (X.F_nice m l (hn.trans hl)).good p hp
    have e : X.F n l hl t * X.F n l hl s = X.F m l (hn.trans hl) p * r := by
      apply X.of_inj l
      rw [map_mul, map_mul, of_F, of_F, of_F, hc]
    rw [← X.of_F (hn.trans hl) p, ← X.of_F hl t, ← X.of_F hl s]
    exact (h1.dvd_or_dvd ⟨r, e⟩).imp (map_dvd _) (map_dvd _)

theorem bad_split' (m : ℕ) (p) (hp : (X.seq m).Bad p) : ∃ a b : X.L, Prime a ∧ Prime b ∧
    a ∈ X.LN ∧ b ∈ X.LP ∧ Associated (a * b) (X.of m p) := by
  obtain ⟨a, b, ha, hb, haN, hbP, h⟩ := (X.seq m).bad_split hp
  refine ⟨X.of (m + 1) a, X.of (m + 1) b, X.good_prime (m + 1) a ha, X.good_prime (m + 1) b hb,
    (X.mem_LN (m + 1) a).2 haN, (X.mem_LP (m + 1) b).2 hbP, ?_⟩
  have h1 := h.map (X.of (m + 1))
  have h2 : X.of (m + 1) ((X.seq m).nx p) = X.of m p := by
    rw [← X.of_F (Nat.le_succ m) p, F_succ X m m le_rfl, F_self]; rfl
  have h3 : X.of (m + 1) (a * b) = X.of (m + 1) a * X.of (m + 1) b := map_mul (X.of (m + 1)) a b
  rw [← h3, ← h2]; exact h1

/-- Homogeneous elements of a stage factor into homogeneous primes. -/
theorem stage_primes (m : ℕ) {n : ℤ} {t} (ht : (X.seq m).G.Hm n t) (h0 : t ≠ 0) :
    ∃ s : Multiset (X.seq m).T, (∀ p ∈ s, (X.seq m).HPr p) ∧ Associated s.prod t := by
  obtain ⟨s, hs, ha⟩ := UniqueFactorizationMonoid.exists_prime_factors t h0
  refine ⟨s, fun p hp => ⟨hs p hp, ?_⟩, ha⟩
  obtain ⟨c, hc⟩ := (Multiset.dvd_prod hp).trans ha.dvd
  subst hc
  exact ht.factor h0

theorem L_primes {n : ℤ} {z : X.L} (hz : z ∈ X.LH n) (h0 : z ≠ 0) :
    ∃ s : Multiset X.L, (∀ p ∈ s, Prime p) ∧ Associated s.prod z := by
  obtain ⟨m, t, rfl⟩ := X.ex z
  rw [mem_LH] at hz
  obtain ⟨s, hs, ha⟩ := X.stage_primes m hz (fun h => h0 (by rw [h, map_zero]))
  suffices h : ∃ s' : Multiset X.L, (∀ p ∈ s', Prime p) ∧ Associated s'.prod (X.of m s.prod) from
    h.imp fun s' h => ⟨h.1, h.2.trans (ha.map (X.of m))⟩
  clear ha
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons p s ih =>
    obtain ⟨s', h1, h2⟩ := ih fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    have hp := hs p (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, map_mul]
    by_cases hb : p ∈ (X.seq m).G.N ∧ p ∈ (X.seq m).G.P
    · obtain ⟨a, b, ha, hb, -, -, h⟩ := X.bad_split' m p ⟨hp, hb⟩
      refine ⟨a ::ₘ b ::ₘ s', fun q hq => ?_, ?_⟩
      · rcases Multiset.mem_cons.1 hq with rfl | hq
        · exact ha
        rcases Multiset.mem_cons.1 hq with rfl | hq
        · exact hb
        · exact h1 q hq
      · rw [Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc]; exact h.mul_mul h2
    · refine ⟨X.of m p ::ₘ s', fun q hq => ?_, ?_⟩
      · rcases Multiset.mem_cons.1 hq with rfl | hq
        · exact X.good_prime m p ⟨hp, hb⟩
        · exact h1 q hq
      · rw [Multiset.prod_cons]; exact (Associated.refl _).mul_mul h2

/-- No homogeneous prime of `L` is bad. -/
theorem not_bad {n : ℤ} {z : X.L} (hp : Prime z) (hz : z ∈ X.LH n) (hN : z ∈ X.LN) (hP : z ∈ X.LP) :
    False := by
  obtain ⟨m, t, rfl⟩ := X.ex z
  rw [mem_LH] at hz
  obtain ⟨s, hs, ha⟩ := X.stage_primes m hz (fun h => hp.ne_zero (by rw [h, map_zero]))
  have h1 : X.of m t ∣ (s.map (X.of m)).prod := by
    rw [← map_multiset_prod]; exact (ha.map (X.of m)).symm.dvd
  obtain ⟨q, hq, hd⟩ := hp.exists_mem_multiset_dvd h1
  obtain ⟨p, hps, rfl⟩ := Multiset.mem_map.1 hq
  have hbad : (X.seq m).Bad p := ⟨hs p hps, (X.mem_LN m p).1 (Ideal.mem_of_dvd _ hd hN),
    (X.mem_LP m p).1 (Ideal.mem_of_dvd _ hd hP)⟩
  obtain ⟨a, b, -, -, haN, hbP, h⟩ := X.bad_split' m p hbad
  have h2 : X.of m p ∣ X.of m t := map_dvd _ ((Multiset.dvd_prod hps).trans ha.dvd)
  rcases (associated_of_dvd_dvd (h.dvd.trans h2) (hd.trans h.symm.dvd)).irreducible_iff.2
    hp.irreducible |>.isUnit_or_isUnit rfl with h | h
  · exact X.LN_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ haN h)
  · exact X.LP_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hbP h)

theorem LH_zero_iff {z : X.L} (hz : z ∈ X.LH 0) : z ∈ X.LN ↔ z ∈ X.LP := by
  obtain ⟨m, t, rfl⟩ := X.ex z
  rw [mem_LH] at hz
  rw [mem_LN, mem_LP]; exact hz.zero_iff

theorem LH_neg {n : ℤ} {z : X.L} (hn : n < 0) (hz : z ∈ X.LH n) : z ∈ X.LN := by
  obtain ⟨m, t, rfl⟩ := X.ex z
  rw [mem_LH] at hz; rw [mem_LN]; exact hz.memN hn
theorem LH_pos {n : ℤ} {z : X.L} (hn : 0 < n) (hz : z ∈ X.LH n) : z ∈ X.LP := by
  obtain ⟨m, t, rfl⟩ := X.ex z
  rw [mem_LH] at hz; rw [mem_LP]; exact hz.memP hn

theorem LH_mul {m n : ℤ} {a b : X.L} (ha : a ∈ X.LH m) (hb : b ∈ X.LH n) : a * b ∈ X.LH (m + n) := by
  obtain ⟨l, -, t, s, rfl, rfl⟩ := X.ex2 a b 0
  rw [mem_LH] at ha hb
  rw [← map_mul, mem_LH]; exact ha.mul hb

theorem LH_al (a : k) : X.of 0 ((X.seq 0).G.al a) ∈ X.LH 0 := by
  rw [mem_LH]; exact (X.seq 0).G.δ_al a

theorem LH_pow {n : ℤ} {a : X.L} (h : a ∈ X.LH n) (m : ℕ) : a ^ m ∈ X.LH (m * n) := by
  induction m with
  | zero => simpa using X.LH_al 1
  | succ m ih => rw [pow_succ]; have := X.LH_mul ih h; rwa [show (m : ℤ) * n + n = ((m + 1 : ℕ) : ℤ) * n by push_cast; ring] at this

/-- Two non-associated good primes of degree `e` give elements of degree `n e` avoiding any prime. -/
theorem LH_avoid {e : ℤ} {a b : X.T} (ha : X.Good a) (hb : X.Good b) (hae : X.G.Hm e a)
    (hbe : X.G.Hm e b) (hab : ¬ a ∣ b) {p : X.L} (hp : Prime p) (n : ℕ) :
    ∃ w ∈ X.LH (n * e), ¬ p ∣ w := by
  have ha' : Prime (X.of 0 a) := X.good_prime 0 a ha
  have hb' : Prime (X.of 0 b) := X.good_prime 0 b hb
  by_cases h : p ∣ X.of 0 a ^ n
  · refine ⟨X.of 0 b ^ n, X.LH_pow ((X.mem_LH e 0 b).2 hbe) n, fun h' => hab (X.dvd_of 0 a b ?_)⟩
    exact ((hp.associated_of_dvd ha' (hp.dvd_of_dvd_pow h)).symm.dvd).trans (hp.dvd_of_dvd_pow h')
  · exact ⟨_, X.LH_pow ((X.mem_LH e 0 a).2 hae) n, h⟩

noncomputable instance : Algebra k X.L := ((X.of 0).comp (X.seq 0).G.al).toAlgebra

/-- The union satisfies everything needed for its degree-zero part. -/
noncomputable def cox {a b s t : X.T} (ha : X.Good a) (hb : X.Good b) (hs : X.Good s) (ht : X.Good t)
    (ha1 : X.G.Hm 1 a) (hb1 : X.G.Hm 1 b) (hs1 : X.G.Hm (-1) s) (ht1 : X.G.Hm (-1) t)
    (hab : ¬ a ∣ b) (hst : ¬ s ∣ t) : Cox k X.L where
  H := X.LH
  alg_mem := X.LH_al
  mul_mem := X.LH_mul
  deg_unique {m n z} h h' h0 := by
    obtain ⟨l, r, rfl⟩ := X.ex z
    rw [mem_LH] at h h'
    exact h.unique h' fun h => h0 (by rw [h, map_zero])
  factor {n z w} h h0 := by
    obtain ⟨l, -, r, q, rfl, rfl⟩ := X.ex2 z w 0
    rw [← map_mul, mem_LH] at h
    obtain ⟨m, hm⟩ := h.factor fun h => h0 (by rw [← map_mul, h, map_zero])
    exact ⟨m, (X.mem_LH m l r).2 hm⟩
  N := X.LN
  P := X.LP
  hN := X.LN_prime
  hP := X.LP_prime
  neg_mem := X.LH_neg
  pos_mem := X.LH_pos
  primes := X.L_primes
  good_N {n p} hp h hn hN := by
    refine X.not_bad hp h hN ?_
    rcases hn.eq_or_lt with rfl | hn
    · exact (X.LH_zero_iff h).1 hN
    · exact X.LH_pos hn h
  good_P {n p} hp h hn hP := by
    refine X.not_bad hp h ?_ hP
    rcases hn.eq_or_lt with rfl | hn
    · exact (X.LH_zero_iff h).2 hP
    · exact X.LH_neg hn h
  avoid {m p} hp _ n := by
    rcases le_or_gt 0 n with hn | hn
    · have := X.LH_avoid ha hb ha1 hb1 hab hp n.toNat
      rwa [Int.toNat_of_nonneg hn, mul_one] at this
    · have := X.LH_avoid hs ht hs1 ht1 hst hp (-n).toNat
      rwa [Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg] at this
  deg_one := ⟨X.of 0 a, (X.mem_LH 1 0 a).2 ha1, X.good_prime 0 a ha⟩

end Stg
end KRULLGP
