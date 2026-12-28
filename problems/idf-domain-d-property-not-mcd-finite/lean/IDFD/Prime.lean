import IDFD.Sandwich
import IDFD.Kappa

/-! Good subalgebras, and the replacement for Lemma 1(iii): a proper two-generated ideal of a good
`S` lies in a prime missing some `uᵢ`. -/

namespace IDFD
open MvPolynomial

variable {L : Type} [Field L] [Algebra ℚ L]

/-- `S` is a stage-`n` ring: it only involves the variables `s_k`, `k < n`, it contains them and all
`ℓ uᵢ`, and its elements are rational at `u = 0`. -/
structure Good (n : ℕ) (S : Subalgebra ℚ (W L)) : Prop where
  fix : ∀ w ∈ S, ∀ c, rh (rr L n c : P L →+* P L) w = w
  rat : ∀ w ∈ S, ∃ p, ph w = qq p
  u : ∀ l i, lu l i ∈ S
  s : ∀ k < n, sv k ∈ S

lemma Good.s0 {n : ℕ} {S : Subalgebra ℚ (W L)} (h : Good n S) (k : ℕ) :
    io (C (rr L n 0 (X k))) ∈ S := by
  rcases lt_or_ge k n with hk | hk
  · rw [rr_lt hk]; exact h.s k hk
  · rw [rr_ge hk]; simp

lemma lu_one (i : Fin 3) : lu (1 : L) i = io (X i) := by
  rw [lu, C_1, C_1, one_mul]

theorem Good.exists_prime [Algebra.IsAlgebraic ℚ L] {n : ℕ} {S : Subalgebra ℚ (W L)}
    (h : Good n S) (a b : S) (hab : ¬ ∃ f g : S, f * a + g * b = 1) :
    ∃ (i : Fin 3) (p : Ideal S), p.IsPrime ∧ a ∈ p ∧ b ∈ p ∧ (⟨lu 1 i, h.u 1 i⟩ : S) ∉ p := by
  by_contra hc
  push Not at hc
  have hrad : ∀ i, (⟨lu 1 i, h.u 1 i⟩ : S) ∈ (Ideal.span {a, b}).radical := by
    intro i
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    exact hc i p hpp (hp (Ideal.subset_span (by simp))) (hp (Ideal.subset_span (by simp)))
  obtain ⟨α, hα⟩ := h.rat a a.2
  obtain ⟨β, hβ⟩ := h.rat b b.2
  by_cases hne : Ideal.span {α, β} = ⊤
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at hne
    obtain ⟨f, g, hfg⟩ := hne
    let f' : S := ⟨_, mem_qq h.s0 f⟩
    let g' : S := ⟨_, mem_qq h.s0 g⟩
    let y : S := 1 - (f' * a + g' * b)
    have fx : ∀ w ∈ S, rr L n 0 (ph w) = ph w := fun w hw => by
      have := ph_rh (rr L n 0 : P L →+* P L) w
      rw [h.fix w hw 0] at this; exact this.symm
    have hy : ph (y : W L) = 0 := by
      have e : (y : W L) = 1 - (io (C (rr L n 0 (qq f))) * a + io (C (rr L n 0 (qq g))) * b) := rfl
      rw [e]
      simp only [map_sub, map_add, map_mul, map_one, ph_io, constantCoeff_C]
      rw [← fx a a.2, ← fx b b.2, hα, hβ]
      simp only [← map_mul, ← map_add]
      rw [hfg]; simp
    obtain ⟨c, hc1, hc2⟩ := sq_mem h.u h.s0 one_ne_zero y.2 hy (h.fix _ y.2 0)
    have hy2 : y ^ 2 = ∑ i, (⟨lu 1 i, h.u 1 i⟩ : S) * ⟨c i, hc1 i⟩ := by
      apply Subtype.ext
      simpa using hc2
    have hy3 : y ∈ (Ideal.span {a, b}).radical := by
      apply (Ideal.radical_isRadical (Ideal.span {a, b}))
      exact ⟨2, hy2 ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hrad i)⟩
    have h1 : (1 : S) ∈ (Ideal.span {a, b}).radical := by
      have : (1 : S) = y + (f' * a + g' * b) := by simp only [y]; ring
      rw [this]
      exact add_mem hy3 (Ideal.le_radical (Ideal.mem_span_pair.2 ⟨f', g', rfl⟩))
    obtain ⟨k, hk⟩ := h1
    rw [one_pow] at hk
    exact hab (Ideal.mem_span_pair.1 hk)
  · refine not_all_pow_mem hα hβ hne fun i => ?_
    obtain ⟨k, hk⟩ := hrad i
    obtain ⟨f, g, hfg⟩ := Ideal.mem_span_pair.1 hk
    refine ⟨k, f, g, ?_⟩
    have := congrArg (Subtype.val) hfg
    rw [← lu_one]
    simpa using this.symm

/-- What one step achieves. -/
def Next (n : ℕ) (a b : W L) (S S' : Subalgebra ℚ (W L)) : Prop :=
  S ≤ S' ∧ Good (n + 1) S' ∧
  (∀ y ∈ S, (∃ z ∈ S', y * z = 1) → ∃ z ∈ S, y * z = 1) ∧
  (a ∈ S → b ∈ S → (¬ ∃ f ∈ S, ∃ g ∈ S, f * a + g * b = 1) →
    ∃ x ∈ S', ∃ a' ∈ S', ∃ b' ∈ S', a = x * a' ∧ b = x * b' ∧
      (¬ ∃ z ∈ S', x * z = 1) ∧ (¬ ∃ z ∈ S', a' * z = 1))

end IDFD
