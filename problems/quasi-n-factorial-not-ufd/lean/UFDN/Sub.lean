import UFDN.Base

/-! The subalgebras `R[x_j]` and `R[x_j, a/x_j]` of the big ring (paper, Section 1). -/

namespace UFDN
universe u
open AddMonoidAlgebra
noncomputable section
variable {k : Type u} [Field k]

abbrev al (c : k) : A k := algebraMap k (A k) c

theorem al_ne {c : k} (hc : c ≠ 0) : al c ≠ 0 :=
  fun h => hc ((algebraMap k (A k)).injective (h.trans (map_zero _).symm))
theorem deg_one (l : E →+ ℤ) : deg l (1 : A k) = 0 := by
  have := deg_mul l (one_ne_zero (α := A k)) one_ne_zero
  rw [mul_one] at this; omega
theorem deg_al (l : E →+ ℤ) (c : k) : deg l (al c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp [deg, al]
  · have : (al c : A k) = AddMonoidAlgebra.single 0 c := by
      rw [al, Algebra.algebraMap_eq_smul_one, one_def, smul_single]; simp
    rw [this, deg_single l 0 hc, map_zero]
theorem deg_pow (l : E →+ ℤ) {a : A k} (ha : a ≠ 0) (n : ℕ) : deg l (a ^ n) = n * deg l a := by
  induction n with
  | zero => simp [deg_one]
  | succ n ih => rw [pow_succ, deg_mul l (pow_ne_zero n ha) ha, ih]; push_cast; ring

/-- "gd-domain" condition: nonconstant elements have degree at least `M`. -/
def GD (M : ℤ) (R : Subalgebra k (A k)) : Prop :=
  ∀ f ∈ R, f ≠ 0 → (∃ c : k, f = al c) ∨ M ≤ deg wt f
def Fresh (R : Subalgebra k (A k)) (j : Ix) : Prop := ∀ f ∈ R, Fr j f

theorem GD.nonneg {M : ℤ} (hM : 0 ≤ M) {R : Subalgebra k (A k)} (h : GD M R) {f : A k}
    (hf : f ∈ R) : 0 ≤ deg wt f := by
  by_cases h0 : f = 0
  · subst h0; simp [deg]
  · rcases h f hf h0 with ⟨c, rfl⟩ | h
    · rw [deg_al]
    · omega
theorem GD.const {R : Subalgebra k (A k)} (h : GD 1 R) {f : A k}
    (hf : f ∈ R) (h0 : f ≠ 0) (hd : deg wt f = 0) : ∃ c : k, c ≠ 0 ∧ f = al c := by
  rcases h f hf h0 with ⟨c, rfl⟩ | h
  · exact ⟨c, by rintro rfl; simp at h0, rfl⟩
  · omega

/-- `R[x_j]` -/
def Poly (R : Subalgebra k (A k)) (j : Ix) : Subalgebra k (A k) where
  carrier := {f | (∀ i < 0, co j i f = 0) ∧ ∀ i, co j i f ∈ R}
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [co_mul (Finset.Subset.refl _)]
    · refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : s < 0
      · rw [hf s hs, zero_mul]
      · rw [hg (i - s) (by omega), mul_zero]
    · exact R.sum_mem fun s _ => R.mul_mem (hf' s) (hg' _)
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [co_add]
    · rw [hf i hi, hg i hi, add_zero]
    · exact R.add_mem (hf' i) (hg' i)
  algebraMap_mem' c := by
    refine ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [co_fr (Fr_alg j c)]
    · rw [ite_eq_right (by omega)]
    · split_ifs
      · exact R.algebraMap_mem c
      · exact R.zero_mem

/-- `R[x_j, a / x_j]` -/
def Split (R : Subalgebra k (A k)) (a : A k) (ha : a ∈ R) (j : Ix) : Subalgebra k (A k) where
  carrier := {f | ∀ i, ∃ r ∈ R, co j i f = a ^ (-i).toNat * r}
  mul_mem' := by
    intro f g hf hg i
    choose r hr hr' using hf
    choose s hs hs' using hg
    refine ⟨∑ t ∈ exps j f, a ^ ((-t).toNat + (-(i - t)).toNat - (-i).toNat) *
      (r t * s (i - t)), R.sum_mem fun t _ => R.mul_mem (R.pow_mem ha _)
        (R.mul_mem (hr _) (hs _)), ?_⟩
    rw [co_mul (Finset.Subset.refl _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hr', hs', ← mul_assoc (a ^ _) (a ^ _), ← pow_add]
    rw [show (-i).toNat + ((-t).toNat + (-(i - t)).toNat - (-i).toNat)
      = (-t).toNat + (-(i - t)).toNat by omega, pow_add]
    ring
  add_mem' := by
    intro f g hf hg i
    obtain ⟨r, hr, hr'⟩ := hf i
    obtain ⟨s, hs, hs'⟩ := hg i
    exact ⟨r + s, R.add_mem hr hs, by rw [co_add, hr', hs', mul_add]⟩
  algebraMap_mem' c := by
    intro i
    rw [co_fr (Fr_alg j c)]
    split_ifs with hi
    · exact ⟨_, R.algebraMap_mem c, by simp [hi]⟩
    · exact ⟨0, R.zero_mem, by simp⟩

theorem mem_Poly {R : Subalgebra k (A k)} {j : Ix} {f : A k} :
    f ∈ Poly R j ↔ (∀ i < 0, co j i f = 0) ∧ ∀ i, co j i f ∈ R := Iff.rfl
theorem mem_Split {R : Subalgebra k (A k)} {a : A k} {ha : a ∈ R} {j : Ix} {f : A k} :
    f ∈ Split R a ha j ↔ ∀ i, ∃ r ∈ R, co j i f = a ^ (-i).toNat * r := Iff.rfl

section
variable {R : Subalgebra k (A k)} {a : A k} {ha : a ∈ R} {j : Ix}

theorem le_Poly (hF : Fresh R j) : R ≤ Poly R j := by
  intro f hf
  refine mem_Poly.mpr ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [co_fr (hF f hf)]
  · rw [ite_eq_right (by omega)]
  · split_ifs
    · exact hf
    · exact R.zero_mem
theorem X_mem_Poly {n : ℤ} (hn : 0 ≤ n) : X j n ∈ Poly R j := by
  have h1 : Fr j (1 : A k) := by
    have := Fr_alg (k := k) j 1
    rwa [map_one] at this
  have : ∀ i, co j i (X j n : A k) = if i = n then 1 else 0 := fun i => by
    simpa using co_fr_X h1 i n
  refine mem_Poly.mpr ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [this]
  · rw [ite_eq_right (by omega)]
  · split_ifs
    · exact R.one_mem
    · exact R.zero_mem
theorem Poly_le_Split : Poly R j ≤ Split R a ha j := by
  rintro f ⟨h1, h2⟩ i
  by_cases hi : i < 0
  · exact ⟨0, R.zero_mem, by rw [h1 i hi, mul_zero]⟩
  · exact ⟨_, h2 i, by rw [show (-i).toNat = 0 by omega, pow_zero, one_mul]⟩
theorem le_Split (hF : Fresh R j) : R ≤ Split R a ha j := (le_Poly hF).trans Poly_le_Split
theorem X_mem_Split {n : ℤ} (hn : 0 ≤ n) : X j n ∈ Split R a ha j :=
  Poly_le_Split (X_mem_Poly hn)
theorem y_mem_Split (hF : Fresh R j) : a * X j (-1) ∈ Split R a ha j := by
  intro i
  rw [co_fr_X (hF a ha)]
  split_ifs with hi
  · exact ⟨1, R.one_mem, by simp [hi]⟩
  · exact ⟨0, R.zero_mem, by simp⟩
theorem xy_eq : X j 1 * (a * X j (-1)) = a := by
  rw [mul_left_comm, ← X_add]; simp

theorem co_mem_Split {f : A k} (hf : f ∈ Split R a ha j) (i : ℤ) : co j i f ∈ R := by
  obtain ⟨r, hr, h⟩ := hf i
  rw [h]; exact R.mul_mem (R.pow_mem ha _) hr

theorem Fresh_of_co {S : Subalgebra k (A k)} {j' : Ix} (h : j' ≠ j) (hF : Fresh R j')
    (hS : ∀ f ∈ S, ∀ i, co j i f ∈ R) : Fresh S j' := by
  intro f hf
  rw [expand (Finset.Subset.refl (exps j f))]
  exact Fr.sum fun i _ => (hF _ (hS f hf i)).mul (Fr_X h i)
theorem Fresh_Split {j' : Ix} (h : j' ≠ j) (hF : Fresh R j') : Fresh (Split R a ha j) j' :=
  Fresh_of_co h hF fun _ hf i => co_mem_Split hf i
theorem Fresh_Poly {j' : Ix} (h : j' ≠ j) (hF : Fresh R j') : Fresh (Poly R j) j' :=
  Fresh_of_co h hF fun _ hf i => hf.2 i

theorem mem_of_Fr {f : A k} (hf : f ∈ Split R a ha j) (h : Fr j f) : f ∈ R := by
  have := co_mem_Split hf 0
  rwa [co_fr h, ite_eq_left rfl] at this

theorem deg_co {f : A k} {i : ℤ} (h : co j i f ≠ 0) :
    deg wt (co j i f) + i * j.2 ≤ deg wt f := by
  have := deg_le h (Le_co (le_deg wt f) i)
  omega

theorem GD_Split {M : ℤ} (hM : 0 ≤ M) (hG : GD M R) (h0 : a ≠ 0) (h1 : M ≤ j.2)
    (h2 : M ≤ deg wt a - j.2) : GD M (Split R a ha j) := by
  intro f hf hf0
  by_cases hc : ∃ i, i ≠ 0 ∧ co j i f ≠ 0
  · right
    obtain ⟨i, hi, hi'⟩ := hc
    have h3 := deg_co hi'
    obtain ⟨r, hr, h⟩ := hf i
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact hi' h
    rw [h, deg_mul wt (pow_ne_zero _ h0) hr0, deg_pow wt h0] at h3
    have h4 := hG.nonneg hM hr
    rcases lt_or_gt_of_ne hi with h5 | h5
    · have h6 : (((-i).toNat : ℕ) : ℤ) = -i := by omega
      rw [h6] at h3
      nlinarith
    · have h6 : (((-i).toNat : ℕ) : ℤ) = 0 := by omega
      rw [h6] at h3
      nlinarith
  · push Not at hc
    exact hG f (mem_of_Fr hf (Fr_iff_co hc)) hf0

theorem GD_Poly {M : ℤ} (hM : 0 ≤ M) (hG : GD M R) (h1 : M ≤ j.2) : GD M (Poly R j) := by
  intro f hf hf0
  by_cases hc : ∃ i, i ≠ 0 ∧ co j i f ≠ 0
  · right
    obtain ⟨i, hi, hi'⟩ := hc
    have h3 := deg_co hi'
    have h4 := hG.nonneg hM (hf.2 i)
    have h5 : 0 < i := by
      by_contra h
      exact hi' (hf.1 i (by omega))
    nlinarith
  · push Not at hc
    have := hf.2 0
    rw [co_fr (Fr_iff_co hc), ite_eq_left rfl] at this
    exact hG f this hf0

/-- atoms, phrased with degrees (equivalent to irreducibility when `GD 1 R`) -/
def Atom (R : Subalgebra k (A k)) (q : A k) : Prop :=
  q ∈ R ∧ q ≠ 0 ∧ 0 < deg wt q ∧ ∀ f ∈ R, ∀ g ∈ R, q = f * g → deg wt f = 0 ∨ deg wt g = 0

/-- 1c: other atoms survive -/
theorem Atom_Split (hG : GD 1 R) (hF : Fresh R j) {q : A k} (hq : Atom R q)
    (had : 0 < deg wt a) (hn : ¬ ∃ c : k, q = al c * a) : Atom (Split R a ha j) q := by
  have key : ∀ f ∈ Split R a ha j, ∀ g ∈ Split R a ha j, ∀ n : ℤ, 0 ≤ n →
      f = co j n f * X j n → g = co j (-n) g * X j (-n) → q = f * g →
      deg wt f = 0 ∨ deg wt g = 0 := by
    intro f hf g hg n hn0 h1 h2 h
    rcases hn0.eq_or_lt with h3 | h3
    · subst h3
      simp only [neg_zero, X_zero, mul_one] at h1 h2
      exact hq.2.2.2 f (h1 ▸ co_mem_Split hf 0) g (h2 ▸ co_mem_Split hg 0) h
    · exfalso
      have hr := co_mem_Split hf n
      obtain ⟨s, hs, hs'⟩ := hg (-n)
      obtain ⟨p, hp⟩ : ∃ p, (- -n).toNat = p + 1 := ⟨(- -n).toNat - 1, by omega⟩
      have h4 : X j n * X j (-n) = (1 : A k) := by rw [← X_add]; simp
      have h5 : q = (co j n f * (a ^ p * s)) * a := by
        have : q = co j n f * co j (-n) g * (X j n * X j (-n)) := by
          rw [h]; conv_lhs => rw [h1, h2]
          ring
        rw [this, h4, hs', hp, pow_succ]; ring
      have h6 := R.mul_mem hr (R.mul_mem (R.pow_mem ha p) hs)
      rcases hq.2.2.2 _ h6 a ha h5 with h7 | h7
      · obtain ⟨c, _, hc⟩ := hG.const h6 (by
          intro h0; rw [h0, zero_mul] at h5; exact hq.2.1 h5) h7
        exact hn ⟨c, by rw [← hc]; exact h5⟩
      · omega
  refine ⟨le_Split hF hq.1, hq.2.1, hq.2.2.1, fun f hf g hg h => ?_⟩
  have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact hq.2.1 h
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact hq.2.1 h
  obtain ⟨n, h1, h2⟩ := homog (j := j) hf0 hg0 (h ▸ hF q hq.1)
  rcases le_total 0 n with hn0 | hn0
  · exact key f hf g hg n hn0 h1 h2 h
  · exact (key g hg f hf (-n) (by omega) h2 (by rw [neg_neg]; exact h1)
      (by rw [h, mul_comm])).symm

/-- 1d: non-divisibility survives -/
theorem ndvd_Split (hF : Fresh R j) {q r : A k} (hq : q ∈ R) (hr : r ∈ R)
    (h : ¬ ∃ s ∈ R, r = q * s) : ¬ ∃ s ∈ Split R a ha j, r = q * s := by
  rintro ⟨s, hs, e⟩
  refine h ⟨co j 0 s, co_mem_Split hs 0, ?_⟩
  rw [← co_fr_mul (hF q hq), ← e, co_fr (hF r hr), ite_eq_left rfl]
end
end
end UFDN
