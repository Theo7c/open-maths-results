import BTQ42.Monoid
import BTQ42.Degree

/-! Step 3 (Theorem A). Instead of counting roots over the algebraic closure, compare exponents modulo
`l^(m+1)`: `f = g ψ` with all exponents of `g` in the subgroup `Hdiv`, while distinct exponents of `f`
lie in distinct cosets. So `g` times one coset part of `ψ` is a monomial, and `g` is a monomial. -/
namespace BTQ42
open Finset

variable {K : Type*} [Field K]

/-- If the exponents of `g` lie in a subgroup `H` and those of `f = g ψ ≠ 0` are pairwise
incongruent mod `H`, then `g` is a monomial. -/
lemma mono_of_cosets {r : ℚ} (H : AddSubgroup ℚ) {f g ψ : KM K r} (hf : f ≠ 0) (e : f = g * ψ)
    (hg : ∀ s ∈ g.coeff.support, (s : ℚ) ∈ H)
    (hd : ∀ s ∈ f.coeff.support, ∀ t ∈ f.coeff.support, (s : ℚ) - t ∈ H → s = t) :
    ¬ NonMonomial g := by
  classical
  obtain ⟨s0, hs0⟩ := supp_nonempty hf
  let P : M r → Prop := fun s => (s : ℚ) - s0 ∈ H
  let ψ1 : KM K r := AddMonoidAlgebra.ofCoeff (ψ.coeff.filter P)
  let ψ2 : KM K r := AddMonoidAlgebra.ofCoeff (ψ.coeff.filter fun s => ¬ P s)
  have hψ : ψ = ψ1 + ψ2 := by
    ext1; exact (Finsupp.filter_add_filter_not ψ.coeff P).symm
  have h1 : ∀ x ∈ (g * ψ1).coeff.support, P x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_supp_mul hx
    have hb' : P b := (Finsupp.mem_support_iff.1 hb |> fun h => by
      by_contra hc; exact h (Finsupp.filter_apply_neg P ψ.coeff hc))
    show ((a + b : M r) : ℚ) - s0 ∈ H
    have := H.add_mem (hg a ha) hb'
    rw [AddSubmonoid.coe_add, add_sub_assoc]; exact this
  have h2 : ∀ x ∈ (g * ψ2).coeff.support, ¬ P x := by
    intro x hx hPx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_supp_mul hx
    have hb' : ¬ P b := (Finsupp.mem_support_iff.1 hb |> fun h => by
      intro hc; exact h (Finsupp.filter_apply_neg (fun s => ¬ P s) ψ.coeff (not_not.2 hc)))
    apply hb'
    have h3 : ((a + b : M r) : ℚ) - s0 ∈ H := hPx
    have := H.sub_mem h3 (hg a ha)
    rw [AddSubmonoid.coe_add] at this
    show (b : ℚ) - s0 ∈ H
    convert this using 1; ring
  have hsum : ∀ x, f.coeff x = (g * ψ1).coeff x + (g * ψ2).coeff x := by
    intro x; rw [e, hψ, mul_add]; rfl
  have key : g * ψ1 = AddMonoidAlgebra.single s0 (f.coeff s0) := by
    ext x
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hP : P x
    · have h0 : (g * ψ2).coeff x = 0 := by
        by_contra hc; exact h2 x (Finsupp.mem_support_iff.2 hc) hP
      have hfx : f.coeff x = (g * ψ1).coeff x := by rw [hsum, h0, add_zero]
      split_ifs with hx
      · rw [← hfx, hx]
      · rw [← hfx]; by_contra hc
        exact hx (hd x (Finsupp.mem_support_iff.2 hc) s0 hs0 hP).symm
    · have h0 : (g * ψ1).coeff x = 0 := by
        by_contra hc; exact hP (h1 x (Finsupp.mem_support_iff.2 hc))
      rw [h0]
      split_ifs with hx
      · subst hx; exact absurd (by show (s0 : ℚ) - s0 ∈ H; simp) hP
      · rfl
  exact (mono_of_mul (Finsupp.mem_support_iff.1 hs0) key).1

lemma thmA_deg {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q) {f : KM K (p / q)}
    {l e m : ℕ} (hf : f ≠ 0) (h : Admissible f l e m) {g : KM K (p / q)} (hgf : g ∣ f)
    (hg : NonMonomial g) : ((p : ℚ) / q) ^ m ≤ deg g := by
  obtain ⟨hl, hlp, hint, hw⟩ := h
  have hq : 0 < q := by omega
  by_contra hlt
  push Not at hlt
  obtain ⟨ψ, hψ⟩ := hgf
  refine mono_of_cosets (Hdiv l m q) hf hψ
    (fun s hs => small_mem (by omega) hpq hlp m s.2 ((le_deg hs).trans_lt hlt)) ?_ hg
  intro s hs t ht hst
  obtain ⟨z1, h1⟩ := hint s hs
  obtain ⟨z2, h2⟩ := hint t ht
  have h0 : (s : ℚ) - t = 0 := by
    refine Hdiv_eq_zero (Nat.Coprime.coprime_dvd_left hlp hc) hq hst (e := e) (z := z1 - z2)
      (by push_cast; rw [mul_sub, h1, h2]) ?_
    refine lt_of_le_of_lt ?_ hw
    have hqe : (0 : ℚ) < (q : ℚ) ^ e := by positivity
    rw [abs_mul, abs_of_pos hqe]
    refine mul_le_mul_of_nonneg_left ?_ hqe.le
    have := le_deg hs; have := le_deg ht; have := ord_le hs; have := ord_le ht
    rw [abs_le]; constructor <;> linarith
  exact Subtype.ext (by linarith)

lemma thmA_card {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q) {f : KM K (p / q)}
    {l e m : ℕ} (hf : f ≠ 0) (h : Admissible f l e m) {u : Multiset (KM K (p / q))}
    (hu : u.prod ∣ f) (hn : ∀ a ∈ u, NonMonomial a) :
    u.card ≤ ⌊deg f / ((p : ℚ) / q) ^ m⌋₊ := by
  have hr : 0 < (p : ℚ) / q := by
    have : 0 < q := by omega
    positivity
  obtain ⟨v, hv⟩ := hu
  have h0 : u.prod ≠ 0 := by rintro h0; rw [h0, zero_mul] at hv; exact hf hv
  have hv0 : v ≠ 0 := by rintro rfl; rw [mul_zero] at hv; exact hf hv
  have h1 := deg_multiset hr h0 (c := ((p : ℚ) / q) ^ m) fun a ha =>
    thmA_deg hc hp hpq hf h ((Multiset.dvd_prod ha).trans ⟨v, hv⟩) (hn a ha)
  have h2 := deg_mul h0 hv0
  rw [← hv] at h2
  have h3 := deg_nonneg hr v
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem theoremA : TheoremA := by
  intro K _ p q hc hp hpq f l e m hf h
  exact ⟨fun g hg hn => thmA_deg hc hp hpq hf h hg hn, fun t ht u hu hn =>
    thmA_card hc hp hpq hf h (ht ▸ Multiset.prod_dvd_prod_of_le hu) hn⟩

/-- Suitable `l, e, m` always exist. -/
lemma exists_admissible {p q : ℕ} (hp : 1 < p) (hpq : p < q) (f : KM K (p / q)) :
    ∃ l e m, Admissible f l e m := by
  have hq : 0 < q := by omega
  have h1 : ∀ s : M ((p : ℚ) / q), ∃ e : ℕ, ∃ z : ℤ, (q : ℚ) ^ e * s = z := by
    intro s
    obtain ⟨w, hw⟩ := exists_word s.2
    obtain ⟨N, hN⟩ := exists_bound w
    obtain ⟨z, hz⟩ := int_sum (p := p) hq w N
    exact ⟨N, z, by rw [← hw, val_eq_sum _ w N hN, hz]⟩
  choose E z hz using h1
  let e := f.coeff.support.sup E
  have hl := Nat.minFac_prime (n := p) (by omega)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((q : ℚ) ^ e * (deg f - ord f))
    (show (1 : ℚ) < p.minFac by exact_mod_cast hl.one_lt)
  refine ⟨p.minFac, e, m, hl, Nat.minFac_dvd p, fun s hs => ?_, hm.trans_le ?_⟩
  · refine ⟨q ^ (e - E s) * z s, ?_⟩
    have : e = (e - E s) + E s := (Nat.sub_add_cancel (Finset.le_sup hs)).symm
    push_cast
    rw [← hz s, ← mul_assoc, ← pow_add, ← this]
  · exact pow_le_pow_right₀ (by exact_mod_cast hl.one_lt.le) (Nat.le_succ m)

end BTQ42
