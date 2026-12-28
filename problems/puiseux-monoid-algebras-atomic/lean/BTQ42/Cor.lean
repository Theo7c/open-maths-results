import BTQ42.ThmA
import BTQ42.Chain

/-! Step 4: Corollaries B, C and D. -/
namespace BTQ42
open Finset

variable {K : Type*} [Field K]

lemma single_dvd_of {r : ℚ} (d : M r) (g : KM K r) (h : ∀ s ∈ g.coeff.support, ∃ t : M r, s = d + t) :
    (AddMonoidAlgebra.single d 1 : KM K r) ∣ g := by
  rw [← AddMonoidAlgebra.sum_coeff_single g]
  refine Finset.dvd_sum fun s hs => ?_
  obtain ⟨t, ht⟩ := h s hs
  exact ⟨AddMonoidAlgebra.single t (g.coeff s), by rw [AddMonoidAlgebra.single_mul_single, one_mul, ← ht]⟩

/-- Monomial divisors divide every exponent. -/
lemma exp_of_dvd {r : ℚ} {d : M r} {a : K} {g ψ : KM K r}
    (h : g = AddMonoidAlgebra.single d a * ψ) {s : M r} (hs : s ∈ g.coeff.support) :
    ∃ t ∈ ψ.coeff.support, s = d + t := by
  rw [h] at hs
  obtain ⟨x, hx, t, ht, e⟩ := mem_supp_mul hs
  have : x = d := by
    rw [AddMonoidAlgebra.coeff_single] at hx
    simpa using Finsupp.support_single_subset hx
  exact ⟨t, ht, by rw [← e, this]⟩

theorem corollaryB : CorollaryB := by
  intro K _ p q hc hp hpq f hf _ he
  refine ⟨exists_admissible hp hpq f, fun l e m h t ht hprod => ?_⟩
  refine thmA_card hc hp hpq hf h (dvd_of_eq hprod) fun a ha => ?_
  by_contra hn
  have hdvd : a ∣ f := hprod ▸ Multiset.dvd_prod ha
  obtain ⟨ψ, hψ⟩ := hdvd
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hψ; exact hf hψ
  obtain ⟨s, c, hc0, rfl⟩ := eq_single_of ha0 hn
  have hs : s ≠ 0 := by rintro rfl; exact ht _ ha (single_zero_isUnit hc0)
  exact he s hs fun x hx => by
    obtain ⟨t, _, h⟩ := exp_of_dvd hψ hx
    exact ⟨t, h⟩

/-- A product of nonunit monomials is a monomial whose exponent is a sum of as many nonzero elements. -/
lemma prod_monomials {r : ℚ} (u : Multiset (KM K r)) (h0 : u.prod ≠ 0)
    (hu : ∀ a ∈ u, ¬ IsUnit a) (hm : ∀ a ∈ u, ¬ NonMonomial a) :
    ∃ (v : Multiset (M r)) (c : K), (∀ x ∈ v, x ≠ 0) ∧ v.card = u.card ∧
      u.prod = AddMonoidAlgebra.single v.sum c := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0, 1, by simp, rfl, by simp [AddMonoidAlgebra.one_def]⟩
  | cons a u ih =>
    rw [Multiset.prod_cons] at h0
    obtain ⟨v, c, h1, h2, h3⟩ := ih (right_ne_zero_of_mul h0)
      (fun b hb => hu b (Multiset.mem_cons_of_mem hb)) fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    obtain ⟨s, b, hb, rfl⟩ := eq_single_of (left_ne_zero_of_mul h0) (hm a (Multiset.mem_cons_self _ _))
    have hs : s ≠ 0 := by
      rintro rfl; exact hu _ (Multiset.mem_cons_self _ _) (single_zero_isUnit hb)
    refine ⟨s ::ₘ v, b * c, fun x hx => ?_, by simp [h2], ?_⟩
    · rcases Multiset.mem_cons.1 hx with rfl | hx
      exacts [hs, h1 x hx]
    · rw [Multiset.prod_cons, h3, AddMonoidAlgebra.single_mul_single, Multiset.sum_cons]

/-- If some exponent of `g` has a small word, `g` has bounded factorization length. -/
lemma dvdBound_of_small {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q)
    {g : KM K (p / q)} {s : M ((p : ℚ) / q)} (hs : s ∈ g.coeff.support) {c : ℕ →₀ ℕ}
    (hcp : ∀ i, c i < p) (hsc : (s : ℚ) = val ((p : ℚ) / q) c) : ∃ n, DvdBound g n := by
  classical
  have hg : g ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨l, e, m, h⟩ := exists_admissible hp hpq g
  refine ⟨⌊deg g / ((p : ℚ) / q) ^ m⌋₊ + c.degree, fun t ht hd => ?_⟩
  have hsplit := Multiset.filter_add_not (fun a : KM K (p / q) => NonMonomial a) t
  have hd1 : (t.filter fun a => NonMonomial a).prod ∣ g :=
    (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans hd
  have hd2 : (t.filter fun a => ¬ NonMonomial a).prod ∣ g :=
    (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans hd
  have h1 := thmA_card hc hp hpq hg h hd1 fun a ha => (Multiset.mem_filter.1 ha).2
  obtain ⟨v, b, hv, hcard, hprod⟩ := prod_monomials _ (ne_zero_of_dvd_ne_zero hg hd2)
    (fun a ha => ht a (Multiset.mem_filter.1 ha).1) fun a ha => (Multiset.mem_filter.1 ha).2
  obtain ⟨ψ, hψ⟩ := hd2
  rw [hprod] at hψ
  obtain ⟨z, _, hz⟩ := exp_of_dvd hψ hs
  have h2 := length_bound hc (by omega) hpq hcp v hv z (by rw [← hz, hsc])
  rw [← hsplit, Multiset.card_add, ← hcard]
  omega

lemma irreducible_pow {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q) (n : ℕ) :
    Irreducible (AddMonoidAlgebra.single ⟨_, pow_mem_M ((p : ℚ) / q) n⟩ 1 : KM K (p / q)) := by
  have hr : 0 < (p : ℚ) / q := by
    have : 0 < q := by omega
    positivity
  have h0 : (AddMonoidAlgebra.single ⟨_, pow_mem_M ((p : ℚ) / q) n⟩ 1 : KM K (p / q)) ≠ 0 :=
    AddMonoidAlgebra.single_ne_zero.2 one_ne_zero
  rw [irreducible_iff]
  constructor
  · rw [isUnit_iff_deg hr h0, deg_single one_ne_zero]
    exact (pow_pos hr n).ne'
  · intro a b hab
    have h0' := h0
    rw [hab] at h0'
    obtain ⟨ha, hb⟩ := mono_of_mul one_ne_zero hab.symm
    obtain ⟨y, α, hα, rfl⟩ := eq_single_of (left_ne_zero_of_mul h0') ha
    obtain ⟨z, β, hβ, rfl⟩ := eq_single_of (right_ne_zero_of_mul h0') hb
    rw [AddMonoidAlgebra.single_mul_single] at hab
    have h1 := congrArg deg hab
    rw [deg_single one_ne_zero, deg_single (mul_ne_zero hα hβ)] at h1
    rcases pow_atom hc hp hpq n y z h1.symm with rfl | rfl
    · exact Or.inl (single_zero_isUnit hα)
    · exact Or.inr (single_zero_isUnit hβ)

lemma atomic_single {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q)
    (d : M ((p : ℚ) / q)) : AtomicElt (AddMonoidAlgebra.single d 1 : KM K (p / q)) := by
  obtain ⟨x, hx⟩ := d
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact Or.inr ⟨{_}, by simpa using irreducible_pow hc hp hpq n, by simp⟩
  | zero => exact Or.inl (single_zero_isUnit one_ne_zero)
  | add x y hx hy ihx ihy =>
    have := ihx.mul ihy
    rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this

/-- The common core of Corollary C. -/
lemma core {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q)
    (S : Finset (KM K (p / q))) (hS : S.Nonempty) (h0 : ∀ s ∈ S, s ≠ 0) :
    ∃ d : KM K (p / q), AtomicElt d ∧ (∀ s ∈ S, d ∣ s) ∧
      ∃ s ∈ S, ∃ b n, s = d * b ∧ DvdBound b n := by
  classical
  obtain ⟨g1, hg1⟩ := hS
  obtain ⟨x, hx⟩ := supp_nonempty (h0 g1 hg1)
  obtain ⟨d, hd, s, hs, c, hcp, hsc⟩ := common_divisor (p := p) (q := q) (by omega) (by omega)
    (S.biUnion fun g => g.coeff.support) ⟨x, Finset.mem_biUnion.2 ⟨g1, hg1, hx⟩⟩
  have hdvd : ∀ g ∈ S, (AddMonoidAlgebra.single d 1 : KM K (p / q)) ∣ g := fun g hg =>
    single_dvd_of d g fun s hs => hd s (Finset.mem_biUnion.2 ⟨g, hg, hs⟩)
  obtain ⟨g, hg, hsg⟩ := Finset.mem_biUnion.1 hs
  obtain ⟨b, hb⟩ := hdvd g hg
  obtain ⟨t, ht, hst⟩ := exp_of_dvd hb hsg
  obtain ⟨n, hn⟩ := dvdBound_of_small hc hp hpq ht hcp (by
    rw [hst, AddSubmonoid.coe_add] at hsc; linarith)
  exact ⟨_, atomic_single hc hp hpq d, hdvd, g, hg, b, n, hb, hn⟩

lemma atomicDomain_pq {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q) :
    AtomicDomain (KM K (p / q)) := by
  refine ⟨inferInstance, fun f hf => ?_⟩
  obtain ⟨d, hd, _, s, hs, b, n, hb, hn⟩ := core hc hp hpq {f} (by simp) (by simpa using hf)
  rw [Finset.mem_singleton] at hs
  subst hs
  rw [hb]
  exact hd.mul (hn.atomic n b)

theorem corollaryC : CorollaryC := by
  intro K _ p q hc hp hpq
  refine ⟨fun S hS h0 => ?_, atomicDomain_pq hc hp hpq, inferInstance, fun S hS h0 => ?_⟩
  · obtain ⟨d, h1, h2, s, hs, b, n, hb, hn⟩ := core hc hp hpq S hS h0
    exact ⟨d, h1, h2, s, hs, b, hb, hn.accp n b⟩
  · obtain ⟨d, h1, h2, s, hs, b, n, hb, hn⟩ := core hc hp hpq S hS h0
    exact DvdBound.mcd S s hs (h0 s hs) n d b hb hn h2

lemma one_le_of_ne_zero {r : ℚ} (hr : 1 ≤ r) {x : ℚ} (hx : x ∈ M r) : x = 0 ∨ 1 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact Or.inr (one_le_pow₀ hr)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · simpa using hy
    · right; rcases hy with rfl | hy <;> linarith

lemma atomicDomain_ge {r : ℚ} (hr : 1 ≤ r) : AtomicDomain (KM K r) := by
  have hr0 : 0 < r := by linarith
  refine ⟨inferInstance, fun f hf => DvdBound.atomic ⌊deg f⌋₊ f fun t ht hd => ?_⟩
  obtain ⟨v, hv⟩ := hd
  have h0 : t.prod * v ≠ 0 := hv ▸ hf
  have h1 := deg_multiset hr0 (left_ne_zero_of_mul h0) (c := 1) fun a ha => by
    have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero (left_ne_zero_of_mul h0) (Multiset.dvd_prod ha)
    obtain ⟨s, _, hs⟩ := exists_deg ha0
    rw [← hs]
    refine (one_le_of_ne_zero hr s.2).resolve_left fun h => ht a ha ?_
    rw [isUnit_iff_deg hr0 ha0, ← hs, h]
  have h2 := deg_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  rw [← hv] at h2
  have h3 := deg_nonneg hr0 v
  exact Nat.le_floor (by linarith)

/-- For `r = 1/n`, `n ≥ 2`, the monoid has no atoms. -/
lemma not_atomicM {n : ℕ} (hn : 2 ≤ n) : ¬ AtomicM ((1 : ℚ) / n) := by
  intro h
  obtain ⟨t, ht, hs⟩ := h ⟨1, by simpa using pow_mem_M ((1 : ℚ) / n) 0⟩
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rcases t.empty_or_exists_mem with rfl | ⟨a, ha⟩
  · have := congrArg Subtype.val hs
    simp at this
  · obtain ⟨ha0, hat⟩ := ht a ha
    have ha0' : (a : ℚ) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hm : (1 : ℚ) / n * a ∈ M ((1 : ℚ) / n) := mul_r_mem a.2
    rcases hat ⟨_, hm⟩ ⟨_, nsmul_mem hm (n - 1)⟩ (by
      ext
      simp only [AddSubmonoid.coe_add, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring) with h | h
    · have := congrArg Subtype.val h
      simp [hn0, ha0'] at this
    · have := congrArg Subtype.val h
      have h1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
        have : n - 1 ≠ 0 := by omega
        exact_mod_cast this
      simp only [nsmul_eq_mul, ZeroMemClass.coe_zero] at this
      have h2 : (1 : ℚ) / n * a ≠ 0 := by positivity
      exact mul_ne_zero h1 h2 this

theorem corollaryD : CorollaryD := by
  intro K _ r hr hA
  by_cases h1 : 1 ≤ r
  · exact atomicDomain_ge h1
  obtain ⟨p, q, hc, hq, rfl⟩ : ∃ p q : ℕ, p.Coprime q ∧ 0 < q ∧ r = (p : ℚ) / q := by
    refine ⟨r.num.natAbs, r.den, r.reduced, r.den_pos, ?_⟩
    have : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.2 hr.le)]
    rw [this, Rat.num_div_den]
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hpq : p < q := by
    rw [le_div_iff₀ hq', one_mul, not_le] at h1; exact_mod_cast h1
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp at hr
    · exact h
  rcases Nat.lt_or_ge 1 p with h | h
  · exact atomicDomain_pq hc h hpq
  · have : p = 1 := by omega
    subst this
    exact absurd (by simpa using hA) (not_atomicM (n := q) (by omega))

end BTQ42
