import KRULLGP.Overring

/-! `R = T_0` is globally perinormal. -/

universe u

namespace KRULLGP
namespace Cox
variable {k T : Type u} [Field k] [CommRing T] [IsDomain T] [Algebra k T] (D : Cox k T)

local notation "A" => algebraMap D.R (FractionRing D.R)

/-- `R_{pp π}` is a valuation ring: what is not in it has its inverse in the maximal ideal. -/
theorem not_inLoc {p : T} (h : D.HP p) {z : (FractionRing D.R)} (hz : ¬ InLocalizationAt D.R (D.pp p) z) :
    ∃ r ∈ D.pp p, ∃ s ∉ D.pp p, z * A r = A s := by
  have hpr := h.pp_prime
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors D.R) z
  simp only at e
  have hb : (b : D.R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha : a ≠ 0 := by
    rintro rfl
    refine hz ⟨0, 1, fun h => hpr.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    rw [map_zero] at e ⊢
    rw [(mul_eq_zero.1 e).resolve_right (fun h => hb (D.algK_inj (by rw [h, map_zero]))), zero_mul]
  obtain ⟨ϖ, w, n, hϖ, hw, hn, hwn⟩ := h.unif
  obtain ⟨m, g, hg, hd⟩ := exists_pow_mul h.1 ha
  obtain ⟨m', g', hg', hd'⟩ := exists_pow_mul h.1 hb
  obtain ⟨s, hs, t, ht, e1⟩ := h.normal hϖ hw hn hwn hg hd
  obtain ⟨s', hs', t', ht', e2⟩ := h.normal hϖ hw hn hwn hg' hd'
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rcases mul_eq_zero.1 hϖ.symm with h1 | h1
    · exact h.1.ne_zero h1
    · exact hw (h1 ▸ dvd_zero _)
  have hK : A ϖ ≠ 0 := fun h => hϖ0 (D.algK_inj (by rw [h, map_zero]))
  have e1' := congrArg A e1
  have e2' := congrArg A e2
  simp only [map_mul, map_pow] at e1' e2'
  -- `z ϖ^m' t' s = ϖ^m t s'`
  have E : z * (A ϖ ^ m' * (A t' * A s)) = A ϖ ^ m * (A t * A s') := by
    rw [← mul_assoc (A ϖ ^ m'), ← mul_assoc (A ϖ ^ m), ← e1', ← e2', ← e]; ring
  rcases le_or_gt m' m with hm | hm
  · exfalso
    refine hz ⟨ϖ ^ (m - m') * (t * s'), t' * s, fun h => (hpr.mem_or_mem h).elim ht' hs, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero m' hK)
    simp only [map_mul, map_pow]
    rw [← mul_assoc (A ϖ ^ m') (A ϖ ^ (m - m')), ← pow_add, Nat.add_sub_cancel' hm, ← E]; ring
  · refine ⟨ϖ ^ (m' - m) * (t' * s), ?_, t * s', fun h => (hpr.mem_or_mem h).elim ht hs', ?_⟩
    · refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ?_ _ (by omega))
      rw [mem_pp, hϖ]; exact dvd_mul_right _ _
    · apply mul_left_cancel₀ (pow_ne_zero m hK)
      simp only [map_mul, map_pow]
      rw [← E]
      nth_rewrite 2 [show m' = m + (m' - m) by omega]
      rw [pow_add]; ring

section ovr
variable (S : Subalgebra D.R (FractionRing D.R))

/-- `S ⊆ R_{pp π}`. -/
def Sub (p : T) : Prop := ∀ z ∈ S, InLocalizationAt D.R (D.pp p) z

variable [hGD : Algebra.HasGoingDown D.R S]

theorem sub_of_le {p : T} (h : D.HP p) (Q : Ideal S) [Q.IsPrime] (hle : D.pp p ≤ Q.under D.R) :
    D.Sub S p := by
  have hpr := h.pp_prime
  have : Q.LiesOver (Q.under D.R) := ⟨rfl⟩
  obtain ⟨Q', -, hQ', hl⟩ := Ideal.exists_ideal_le_liesOver_of_le (S := S) (q := Q.under D.R) Q hle
  intro z hz
  by_contra hcon
  obtain ⟨r, hr, s, hs, e⟩ := D.not_inLoc h hcon
  apply hs
  rw [hl.over] at hr ⊢
  rw [Ideal.mem_comap] at hr ⊢
  have : algebraMap D.R S s = ⟨z, hz⟩ * algebraMap D.R S r := Subtype.ext e.symm
  rw [this]
  exact Q'.mul_mem_left _ hr

/-- If `S ⊄ R_{pp π}` then `(pp π) S = S`. -/
theorem map_top {p : T} (h : D.HP p) (hn : ¬ D.Sub S p) : (D.pp p).map (algebraMap D.R S) = ⊤ := by
  by_contra hne
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
  have := hQ.isPrime
  exact hn (D.sub_of_le S h Q (Ideal.map_le_iff_le_comap.1 hle))

/-- `S` is the intersection of the `R_{pp π}` containing it. -/
theorem mem_of_forall {z : (FractionRing D.R)} (hz : ∀ p, D.HP p → D.Sub S p → InLocalizationAt D.R (D.pp p) z) :
    z ∈ S := by
  let J : Ideal S :=
    { carrier := {y | z * (y : (FractionRing D.R)) ∈ S}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change z * ((a : (FractionRing D.R)) + b) ∈ S
        rw [mul_add]; exact add_mem ha hb
      smul_mem' := fun c a ha => by
        change z * ((c : (FractionRing D.R)) * a) ∈ S
        rw [mul_left_comm]; exact MulMemClass.mul_mem c.2 ha }
  by_cases hJ : J = ⊤
  · have : (1 : S) ∈ J := hJ ▸ Submodule.mem_top
    change z * ((1 : S) : (FractionRing D.R)) ∈ S at this
    simpa using this
  exfalso
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hJ
  have := hQ.isPrime
  obtain ⟨t, ht, hs⟩ := D.denom_clear z
  obtain ⟨s, hsq, hd⟩ := D.avoid_prod (Q.under D.R) t fun p hp hle' =>
    (ht p hp).2 (hz p (ht p hp).1 (D.sub_of_le S (ht p hp).1 Q hle'))
  obtain ⟨r, hr⟩ := hs s hd
  refine hsq (hle ?_)
  change z * A s ∈ S
  rw [hr]; exact S.algebraMap_mem r

/-- The heart of the matter: the primes where `S` has denominators cannot all lie outside a prime ideal
`N` of `T` containing one `pp π` with `S ⊄ R_{pp π}`. -/
theorem no_one_sided (N : Ideal T) (hN : N.IsPrime) {p : T} (h : D.HP p) (hn : ¬ D.Sub S p)
    (hpN : ∀ r ∈ D.pp p, (r : T) ∈ N) (hF : ∀ q, D.HP q → ¬ D.Sub S q → q ∉ N) : False := by
  have h1 : (1 : S) ∈ (D.pp p).map (algebraMap D.R S) := by rw [D.map_top S h hn]; trivial
  -- elements of `(pp π) S` have a numerator in `N` and a denominator outside `N`
  have key : ∀ y ∈ (D.pp p).map (algebraMap D.R S), ∃ (a b : D.R) (d g : T), b ≠ 0 ∧
      (y : (FractionRing D.R)) * A b = A a ∧ (a : T) * d = b * g ∧ d ∉ N ∧ g ∈ N := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, rfl⟩ := hy
      exact ⟨r, 1, 1, r, one_ne_zero, by rw [map_one, mul_one]; rfl, by simp,
        fun h => hN.ne_top ((Ideal.eq_top_iff_one _).2 h), hpN r hr⟩
    | zero => exact ⟨0, 1, 1, 0, one_ne_zero, by simp, by simp,
        fun h => hN.ne_top ((Ideal.eq_top_iff_one _).2 h), zero_mem _⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨a, b, d, g, hb, e, e', hd, hg⟩ := hy
      obtain ⟨a', b', d', g', hb', f, f', hd', hg'⟩ := hy'
      refine ⟨a * b' + a' * b, b * b', d * d', g * d' + g' * d, mul_ne_zero hb hb', ?_, ?_,
        fun h => (hN.mem_or_mem h).elim hd hd', add_mem (N.mul_mem_right _ hg) (N.mul_mem_right _ hg')⟩
      · simp only [map_add, map_mul, ← e, ← f]
        change ((y : (FractionRing D.R)) + y') * _ = _
        ring
      · change ((a : T) * b' + a' * b) * (d * d') = (b * b') * (g * d' + g' * d)
        linear_combination (b' * d' : T) * e' + (b * d : T) * f'
    | smul c y _ hy =>
      obtain ⟨a, b, d, g, hb, e, e', hd, hg⟩ := hy
      obtain ⟨a', b', t, g', hb', f, f', ht⟩ := D.denom (c : (FractionRing D.R))
      refine ⟨a' * a, b' * b, t.prod * d, g' * g, mul_ne_zero hb' hb, ?_, ?_, ?_, N.mul_mem_left _ hg⟩
      · simp only [map_mul, ← e, ← f]
        change ((c : (FractionRing D.R)) * y) * _ = _
        ring
      · change ((a' : T) * a) * (t.prod * d) = (b' * b) * (g' * g)
        linear_combination (a * d : T) * f' + (b' * g' : T) * e'
      · intro h
        rcases hN.mem_or_mem h with h | h
        · obtain ⟨q, hq, hqN⟩ := (hN.multiset_prod_mem_iff_exists_mem t).1 h
          exact hF q (ht q hq).1 (fun hs => (ht q hq).2 (hs _ c.2)) hqN
        · exact hd h
  obtain ⟨a, b, d, g, hb, e, e', hd, hg⟩ := key 1 h1
  have : a = b := D.algK_inj (by rw [← e]; simp)
  subst this
  exact hd (mul_left_cancel₀ (D.coe_ne_zero hb) e' ▸ hg)

/-- Some product of primes where `S` has denominators clears `t` and has degree zero. -/
theorem balance (t : Multiset T) (ht : ∀ p ∈ t, D.HP p ∧ ¬ D.Sub S p) :
    ∃ w : D.R, t.prod ∣ (w : T) ∧ (w : T) ≠ 0 ∧ ∀ p, D.HP p → p ∣ (w : T) → ¬ D.Sub S p := by
  have hhom : ∀ t : Multiset T, (∀ p ∈ t, D.HP p ∧ ¬ D.Sub S p) → ∃ e, t.prod ∈ D.H e ∧
      (0 < e → ∃ p ∈ t, ∃ n, 0 < n ∧ p ∈ D.H n) ∧ (e < 0 → ∃ p ∈ t, ∃ n, n < 0 ∧ p ∈ D.H n) := by
    intro t
    induction t using Multiset.induction with
    | empty => exact fun _ => ⟨0, by simpa using D.one_mem, by simp, by simp⟩
    | cons p s ih =>
      intro h
      obtain ⟨e, h1, h2, h3⟩ := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
      obtain ⟨⟨_, n, hn⟩, _⟩ := h p (Multiset.mem_cons_self _ _)
      refine ⟨n + e, by rw [Multiset.prod_cons]; exact D.mul_mem hn h1, fun h0 => ?_, fun h0 => ?_⟩
      · by_cases hn0 : 0 < n
        · exact ⟨p, Multiset.mem_cons_self _ _, n, hn0, hn⟩
        · obtain ⟨q, hq, h⟩ := h2 (by omega)
          exact ⟨q, Multiset.mem_cons_of_mem hq, h⟩
      · by_cases hn0 : n < 0
        · exact ⟨p, Multiset.mem_cons_self _ _, n, hn0, hn⟩
        · obtain ⟨q, hq, h⟩ := h3 (by omega)
          exact ⟨q, Multiset.mem_cons_of_mem hq, h⟩
  obtain ⟨e, he, hpos, hneg⟩ := hhom t ht
  have h0 : t.prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff]; exact fun h => (ht 0 h).1.1.ne_zero rfl
  have hdiv : ∀ p, D.HP p → p ∣ t.prod → ¬ D.Sub S p := by
    intro p hp hd hs
    obtain ⟨q, hq, hd'⟩ := hp.1.exists_mem_multiset_dvd hd
    have e := hp.pp_eq_of_dvd (ht q hq).1 hd'
    refine (ht q hq).2 ?_
    unfold Sub at hs ⊢; rwa [← e]
  -- a second prime `q` of degree `∓ c`, `c > 0`, balances the degree
  have fin : ∀ (q : T) (m : ℤ) (i j : ℕ), D.HP q → ¬ D.Sub S q → q ∈ D.H m → 0 < i →
      i * e + j * m = 0 → ∃ w : D.R, t.prod ∣ (w : T) ∧ (w : T) ≠ 0 ∧
        ∀ p, D.HP p → p ∣ (w : T) → ¬ D.Sub S p := by
    intro q m i j hq hS hm hi hij
    refine ⟨⟨t.prod ^ i * q ^ j, ?_⟩, ?_, ?_, fun p hp hd => ?_⟩
    · rw [mem_R, ← hij]; exact D.mul_mem (D.pow_mem he i) (D.pow_mem hm j)
    · exact Dvd.dvd.mul_right (dvd_pow_self _ hi.ne') _
    · exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hq.1.ne_zero)
    · rcases hp.1.dvd_or_dvd hd with h | h
      · exact hdiv p hp (hp.1.dvd_of_dvd_pow h)
      · have e := hp.pp_eq_of_dvd hq (hp.1.dvd_of_dvd_pow h)
        intro hs; apply hS; unfold Sub at hs ⊢; rwa [← e]
  rcases lt_trichotomy e 0 with h | h | h
  · obtain ⟨p, hp, n, hn, hpn⟩ := hneg h
    by_cases hex : ∃ q, D.HP q ∧ ¬ D.Sub S q ∧ ∃ m, 0 < m ∧ q ∈ D.H m
    · obtain ⟨q, hq, hS, m, hm, hqm⟩ := hex
      refine fin q m m.toNat (-e).toNat hq hS hqm (by omega) ?_
      rw [Int.toNat_of_nonneg hm.le, Int.toNat_of_nonneg (by omega)]; ring
    · push Not at hex
      exfalso
      refine D.no_one_sided S D.P D.hP (ht p hp).1 (ht p hp).2 (fun r hr => ?_) fun q hq hS => ?_
      · obtain ⟨w, hw⟩ := (D.mem_pp).1 hr
        rw [hw]
        refine D.P.mul_mem_left _ (D.pos_mem (n := -n) (by omega) ?_)
        refine D.div_mem hpn (ht p hp).1.1.ne_zero ?_
        rw [← hw, add_neg_cancel]; exact r.2
      · obtain ⟨hqp, m, hm⟩ := id hq
        exact D.good_P hqp hm (not_lt.1 fun h => hex q hq hS m h hm)
  · exact ⟨⟨t.prod, by rw [mem_R, ← h]; exact he⟩, dvd_rfl, h0, hdiv⟩
  · obtain ⟨p, hp, n, hn, hpn⟩ := hpos h
    by_cases hex : ∃ q, D.HP q ∧ ¬ D.Sub S q ∧ ∃ m, m < 0 ∧ q ∈ D.H m
    · obtain ⟨q, hq, hS, m, hm, hqm⟩ := hex
      refine fin q m (-m).toNat e.toNat hq hS hqm (by omega) ?_
      rw [Int.toNat_of_nonneg h.le, Int.toNat_of_nonneg (by omega)]; ring
    · push Not at hex
      exfalso
      refine D.no_one_sided S D.N D.hN (ht p hp).1 (ht p hp).2 (fun r hr => ?_) fun q hq hS => ?_
      · obtain ⟨w, hw⟩ := (D.mem_pp).1 hr
        rw [hw]
        refine D.N.mul_mem_left _ (D.neg_mem (n := -n) (by omega) ?_)
        refine D.div_mem hpn (ht p hp).1.1.ne_zero ?_
        rw [← hw, add_neg_cancel]; exact r.2
      · obtain ⟨hqp, m, hm⟩ := id hq
        exact D.good_N hqp hm (not_lt.1 fun h => hex q hq hS m h hm)

end ovr

theorem globallyPerinormal : GloballyPerinormal D.R := by
  intro S hS
  refine ⟨(IsUnit.submonoid S).comap (algebraMap D.R S), ?_⟩
  refine ⟨fun y => y.2, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · obtain ⟨t, ht, hs⟩ := D.denom_clear (z : (FractionRing D.R))
    obtain ⟨w, hw, hw0, hd⟩ := D.balance S t fun p hp =>
      ⟨(ht p hp).1, fun h => (ht p hp).2 (h _ z.2)⟩
    obtain ⟨r, hr⟩ := hs w hw
    have hwK : A w ≠ 0 := fun h => hw0 (by rw [D.algK_inj (h.trans (map_zero _).symm)]; rfl)
    have hinv : (A w)⁻¹ ∈ S := by
      refine D.mem_of_forall S fun p hp hsub => ⟨1, w, fun hmem => ?_, ?_⟩
      · exact hd p hp ((D.mem_pp).1 hmem) hsub
      · rw [inv_mul_cancel₀ hwK, map_one]
    have hu : IsUnit (algebraMap D.R S w) :=
      IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hwK))
    exact ⟨(r, ⟨w, hu⟩), Subtype.ext hr⟩
  · have : x = y := D.algK_inj (congrArg Subtype.val h)
    rw [this]

end Cox
end KRULLGP
