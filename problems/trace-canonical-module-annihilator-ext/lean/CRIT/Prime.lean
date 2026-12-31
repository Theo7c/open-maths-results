import CRIT.Local
import Mathlib.RingTheory.Depth.Rees

/-! Vanishing of `Ext` by prime filtrations, and by regular elements. -/

open CategoryTheory Abelian IsLocalRing Pointwise

universe u

set_option linter.unusedSectionVars false

namespace TRACE216

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {N Y : Type u} [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]

/-- vanishing on `R/p` for all `p` in the support gives vanishing -/
lemma van_filt (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N] [hN : Module.Finite R N]
    (h : ∀ p ∈ Module.support R N, Van0 R (R ⧸ p.asIdeal) Y n) : Van0 R N Y n := by
  revert h
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => exact fun _ => van0_subsingleton_left n
  | quotient N p e =>
    intro h
    rw [Van0, annExt_congr_left e]
    refine h p ?_
    rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
  | exact N₁ N₂ N₃ f g hf hg hfg h1 h3 =>
    intro h
    refine van_ex_mid hf hfg hg (h1 fun p hp => h p ?_) (h3 fun p hp => h p ?_)
    · exact Module.support_subset_of_injective f hf hp
    · exact Module.support_subset_of_surjective g hg hp

/-- the sequence `0 → N → N → N/xN → 0` -/
lemma smul_seq {x : R} (hx : IsSMulRegular N x) :
    Function.Injective (x • (LinearMap.id : N →ₗ[R] N)) ∧
    Function.Exact (x • (LinearMap.id : N →ₗ[R] N)) (Submodule.mkQ (x • (⊤ : Submodule R N))) ∧
    Function.Surjective (Submodule.mkQ (x • (⊤ : Submodule R N))) := by
  refine ⟨hx, fun y => ?_, Submodule.mkQ_surjective _⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp

variable [IsLocalRing R]

/-- the residue field as a quotient -/
abbrev kk (R : Type u) [CommRing R] [IsLocalRing R] : Type u := R ⧸ maximalIdeal R

lemma quot_reg {q : Ideal R} [q.IsPrime] {y : R} (hy : y ∉ q) : IsSMulRegular (R ⧸ q) y := by
  intro a b h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h : Ideal.Quotient.mk q (y * a) = Ideal.Quotient.mk q (y * b) := h
  rw [Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.2 ((‹q.IsPrime›.mem_or_mem h).resolve_left hy)

/-- the primes in the support of `(R/q)/y` are strictly bigger than `q` -/
lemma supp_quot {q : Ideal R} {y : R} (hy : y ∉ q) {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R ((R ⧸ q) ⧸ (y • (⊤ : Submodule R (R ⧸ q))))) : q < p.asIdeal := by
  have h1 := Module.annihilator_le_of_mem_support hp
  have h2 : ∀ z ∈ q, z ∈ p.asIdeal := fun z hz => h1 (Module.mem_annihilator.2 fun m => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [← map_smul]
    have : z • (Ideal.Quotient.mk q m) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (q.mul_mem_right _ hz)
    rw [this, map_zero])
  refine lt_of_le_of_ne h2 fun h => hy ?_
  rw [h]
  refine h1 (Module.mem_annihilator.2 fun m => ?_)
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

/-- one step: `Ext^i(R/q, Y)` vanishes if `Ext^{i+1}(R/p, Y)` does for all `p > q` -/
lemma van_prime_step [Module.Finite R Y] {q : Ideal R} [q.IsPrime] (hq : q ≠ maximalIdeal R) (n : ℕ)
    (h : ∀ p : PrimeSpectrum R, q < p.asIdeal → Van0 R (R ⧸ p.asIdeal) Y (n + 1)) :
    Van0 R (R ⧸ q) Y n := by
  obtain ⟨y, hy, hyq⟩ := SetLike.exists_of_lt
    (lt_of_le_of_ne (le_maximalIdeal (‹q.IsPrime›.ne_top)) hq)
  obtain ⟨h1, h2, h3⟩ := smul_seq (quot_reg hyq)
  exact van_nak hy h1 h2 h3 (van_filt _ _ fun p hp => h p (supp_quot hyq hp))

/-- vanishing spreads from the residue field to `R/q` for smaller primes -/
lemma van_prime [Module.Finite R Y] (Good : ℕ → Ideal R → Prop)
    (step : ∀ i (p q : Ideal R), p.IsPrime → q.IsPrime → p < q → Good i p → Good (i + 1) q)
    (base : ∀ i, Good i (maximalIdeal R) → Van0 R (kk R) Y i) :
    ∀ (q : Ideal R), q.IsPrime → ∀ i, Good i q → Van0 R (R ⧸ q) Y i := by
  intro q
  induction q using WellFoundedGT.induction with
  | ind q ih =>
    intro hq i hi
    by_cases h : q = maximalIdeal R
    · subst h; exact base i hi
    · exact van_prime_step h i fun p hp => ih _ hp p.2 _ (step _ _ _ hq p.2 hp hi)

/-- if `Ext^i(k, Y) = 0` for all `i > d` then `Ext^i(N, Y) = 0` for all `i > d` -/
lemma van_above [Module.Finite R Y] {d : ℕ} (h : ∀ i, d < i → Van0 R (kk R) Y i)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] {i : ℕ} (hi : d < i) :
    Van0 R N Y i :=
  van_filt _ _ fun p _ => van_prime (fun i _ => d < i) (fun _ _ _ _ _ _ h => h.trans (Nat.lt_succ_self _))
    h _ p.2 i hi

/-- if `Ext^i(k, Y) = 0` for `i < ht m` then `Ext^i(R/p, Y) = 0` for `i < ht p` -/
lemma van_below [Module.Finite R Y] (h : ∀ i : ℕ, (i : ℕ∞) < (maximalIdeal R).height → Van0 R (kk R) Y i)
    (p : Ideal R) [hp : p.IsPrime] {i : ℕ} (hi : (i : ℕ∞) < p.height) : Van0 R (R ⧸ p) Y i :=
  van_prime (fun i q => (i : ℕ∞) < q.height) (fun i p q _ _ hpq h => by
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hpq
    refine lt_of_lt_of_le ?_ h1
    push_cast
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).2 h) h p hp i hi

/-! depth -/

/-- `Ext^i(k, Y) = 0` for `i < t` -/
def Deep (t : ℕ) (Y : Type u) [AddCommGroup Y] [Module R Y] : Prop :=
  ∀ i < t, Van0 R (kk R) Y i

lemma Deep.step [Module.Finite R Y] {t : ℕ} (h : Deep (R := R) (t + 1) Y) :
    ∃ x ∈ maximalIdeal R, IsSMulRegular Y x := by
  have h0 : Subsingleton (kk R →ₗ[R] Y) := by
    have := h 0 (Nat.succ_pos t)
    rw [Van0, Ideal.eq_top_iff_one, mem_annExt_zero] at this
    exact ⟨fun a b => by rw [← one_smul R a, ← one_smul R b, this, this]⟩
  obtain ⟨x, hx, hr⟩ := IsSMulRegular.subsingleton_linearMap_iff.1 h0
  rw [Ideal.annihilator_quotient] at hx
  exact ⟨x, hx, hr⟩

lemma Deep.quot {t : ℕ} (h : Deep (R := R) (t + 1) Y) {x : R} (hx : IsSMulRegular Y x) :
    Deep (R := R) t (Y ⧸ (x • (⊤ : Submodule R Y))) := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := smul_seq hx
  have := co_right (Y := kk R) h1 h2 h3 i
  have a1 := h i (by omega)
  have a2 := h (i + 1) (by omega)
  rw [Van0] at a1 a2
  rwa [a1, a2, Ideal.top_mul, top_le_iff] at this

/-- `Ext^i(N, Y) = 0` when `i > injdim Y - depth N` -/
lemma van_depth [Module.Finite R Y] {d : ℕ}
    (hY : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], ∀ i, d < i → Van0 R N Y i)
    (t : ℕ) : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      Deep (R := R) t N → ∀ i, d < i + t → Van0 R N Y i := by
  induction t with
  | zero => intro N _ _ _ _ i hi; exact hY N i (by omega)
  | succ t ih =>
    intro N _ _ _ hN i hi
    obtain ⟨x, hx, hr⟩ := hN.step
    obtain ⟨h1, h2, h3⟩ := smul_seq hr
    exact van_nak hx h1 h2 h3 (ih _ (hN.quot hr) (i + 1) (by omega))

end
end TRACE216
