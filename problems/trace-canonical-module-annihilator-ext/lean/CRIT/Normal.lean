import CRIT.ExLem

/-! Power series rings over a field, and the subrings used here, are integrally closed. -/

open IsLocalRing nonZeroDivisors

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

/-- completely integrally closed, written without fractions -/
def CIC (A : Type u) [CommRing A] : Prop :=
  ∀ f g c : A, g ≠ 0 → c ≠ 0 → (∀ n : ℕ, g ^ n ∣ c * f ^ n) → g ∣ f

lemma CIC.congr {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (h : CIC B) : CIC A := by
  intro f g c hg hc H
  have := h (e f) (e g) (e c) (by simpa using hg) (by simpa using hc) fun n => by
    simpa using map_dvd e (H n)
  simpa using map_dvd e.symm this

section
open PowerSeries
variable {A : Type u} [CommRing A] [IsDomain A]

lemma exists_X_pow {g : A⟦X⟧} (hg : g ≠ 0) : ∃ (m : ℕ) (g' : A⟦X⟧), constantCoeff g' ≠ 0 ∧ g = X ^ m * g' := by
  classical
  have hex : ∃ m, coeff m g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (PowerSeries.ext fun n => by rw [h n, map_zero])
  obtain ⟨g', hg'⟩ := X_pow_dvd_iff.2 fun m hm => not_not.1 (Nat.find_min hex hm)
  refine ⟨Nat.find hex, g', fun h => Nat.find_spec hex ?_, hg'⟩
  have := coeff_X_pow_mul g' (Nat.find hex) 0
  rw [zero_add, ← hg', coeff_zero_eq_constantCoeff_apply, h] at this
  exact this

/-- one step of the division -/
lemma cic_step (hA : CIC A) {g c : A⟦X⟧} (hg : constantCoeff g ≠ 0) (hc : c ≠ 0) (f : A⟦X⟧)
    (H : ∀ n : ℕ, g ^ n ∣ c * f ^ n) :
    ∃ (a : A) (f' : A⟦X⟧), f = C a * g + X * f' ∧ ∀ n : ℕ, g ^ n ∣ c * f' ^ n := by
  obtain ⟨r, c', hc', rfl⟩ := exists_X_pow hc
  have hXg : ¬ (X : A⟦X⟧) ∣ g := fun h => hg (X_dvd_iff.1 h)
  -- cancel powers of `X`
  have canc : ∀ (n m : ℕ) (y : A⟦X⟧), g ^ n ∣ X ^ m * y → g ^ n ∣ y := by
    rintro n m y ⟨q, hq⟩
    obtain ⟨q', rfl⟩ := X_prime.pow_dvd_of_dvd_mul_left m
      (fun h => hXg (X_prime.dvd_of_dvd_pow h)) (Dvd.intro y hq : X ^ m ∣ g ^ n * q)
    refine ⟨q', mul_left_cancel₀ (pow_ne_zero m X_ne_zero) ?_⟩
    rw [hq]; ring
  have h1 : constantCoeff g ∣ constantCoeff f := hA _ _ (constantCoeff c') hg hc' fun n => by
    have := map_dvd (constantCoeff (R := A)) (canc n r (c' * f ^ n) (by rw [← mul_assoc]; exact H n))
    simpa using this
  obtain ⟨a, ha⟩ := h1
  obtain ⟨f', hf'⟩ : (X : A⟦X⟧) ∣ f - C a * g := X_dvd_iff.2 (by
    rw [map_sub, map_mul, constantCoeff_C, ha, mul_comm, sub_self])
  refine ⟨a, f', by rw [← hf']; ring, fun n => canc n n _ ?_⟩
  have h2 : X ^ n * (X ^ r * c' * f' ^ n) = X ^ r * c' * (f + -(C a * g)) ^ n := by
    rw [← sub_eq_add_neg, hf']; ring
  rw [h2, add_pow, Finset.mul_sum]
  refine Finset.dvd_sum fun i hi => ?_
  have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨q, hq⟩ := H i
  refine ⟨q * ((-C a) ^ (n - i) * (n.choose i : A⟦X⟧)), ?_⟩
  calc _ = (X ^ r * c' * f ^ i) * ((-C a) ^ (n - i) * g ^ (n - i) * (n.choose i : A⟦X⟧)) := by
        rw [show -(C a * g) = (-C a) * g by ring, mul_pow]; ring
    _ = (g ^ i * g ^ (n - i)) * (q * ((-C a) ^ (n - i) * (n.choose i : A⟦X⟧))) := by rw [hq]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi]

lemma cic_unitlike (hA : CIC A) {g c : A⟦X⟧} (hg : constantCoeff g ≠ 0) (hc : c ≠ 0) (f : A⟦X⟧)
    (H : ∀ n : ℕ, g ^ n ∣ c * f ^ n) : g ∣ f := by
  choose! a f' hf using fun f H => cic_step hA hg hc f H
  let F : ℕ → A⟦X⟧ := fun n => Nat.rec f (fun _ x => f' x) n
  have hF : ∀ n, ∀ m : ℕ, g ^ m ∣ c * F n ^ m := fun n => by
    induction n with
    | zero => exact H
    | succ n ih => exact (hf _ ih).2
  have hstep : ∀ n, F n = C (a (F n)) * g + X * F (n + 1) := fun n => (hf _ (hF n)).1
  let h : A⟦X⟧ := mk fun n => a (F n)
  have hh : ∀ n, X ^ n ∣ h - ∑ i ∈ Finset.range n, C (a (F i)) * X ^ i := fun n => by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single m]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, coeff_mk]
    · intro j _ hj
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hj), mul_zero]
    · exact fun h => absurd (Finset.mem_range.2 hm) h
  have hsum : ∀ n, f = (∑ i ∈ Finset.range n, C (a (F i)) * X ^ i) * g + X ^ n * F n := fun n => by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul]
      conv_lhs => rw [ih, hstep n]
      ring
  refine ⟨h, ?_⟩
  rw [← sub_eq_zero]
  ext n
  have : X ^ (n + 1) ∣ f - g * h := by
    obtain ⟨q, hq⟩ := hh (n + 1)
    refine ⟨F (n + 1) - q * g, ?_⟩
    linear_combination (hsum (n + 1)) - g * hq
  rw [X_pow_dvd_iff.1 this n (Nat.lt_succ_self n), map_zero]

lemma CIC.powerSeries (hA : CIC A) : CIC A⟦X⟧ := by
  intro f g c hg hc H
  obtain ⟨m, g', hg', rfl⟩ := exists_X_pow hg
  clear hg
  induction m generalizing f with
  | zero => simpa using cic_unitlike hA hg' hc f (by simpa using H)
  | succ m ih =>
    have hX : (X : A⟦X⟧) ∣ f := by
      by_contra hne
      obtain ⟨r, c', hc', rfl⟩ := exists_X_pow hc
      have h1 : (X : A⟦X⟧) ^ (r + 1) ∣ X ^ r * c' * f ^ (r + 1) :=
        (Dvd.intro (X ^ m * g') (by ring) : (X : A⟦X⟧) ∣ X ^ (m + 1) * g') |>.trans (dvd_refl _) |>
          (pow_dvd_pow_of_dvd · (r + 1)) |>.trans (H (r + 1))
      have h2 := X_prime.pow_dvd_of_dvd_mul_right (r + 1) (fun h => hne (X_prime.dvd_of_dvd_pow h)) h1
      rw [pow_succ] at h2
      exact hc' (X_dvd_iff.1 ((mul_dvd_mul_iff_left (pow_ne_zero r X_ne_zero)).1 h2))
    obtain ⟨f', rfl⟩ := hX
    have := ih f' fun n => by
      refine (mul_dvd_mul_iff_left (pow_ne_zero n (X_ne_zero (R := A)))).1 ?_
      convert H n using 1 <;> ring
    convert mul_dvd_mul_left X this using 1
    ring
end

section
open MvPowerSeries
variable {k : Type u} [Field k]

lemma cic_PS : ∀ N : ℕ, CIC (PS k N)
  | 0 => fun f g c hg _ _ => by
    have h : constantCoeff g ≠ 0 := fun h => hg (by
      ext e
      rw [Subsingleton.elim e 0]; exact h)
    exact ⟨g⁻¹ * f, by rw [← mul_assoc, MvPowerSeries.mul_inv_cancel _ h, one_mul]⟩
  | N + 1 => (CIC.powerSeries (cic_PS N)).congr (finSuccEquiv k N).toRingEquiv

/-- the subring of exponents in `S` is integrally closed when `S` is the intersection of `ℕ^N` with a group -/
theorem normal_RS {N : ℕ} {S : AddSubmonoid (Ex N)} (hS : ∀ a ∈ S, ∀ e, e + a ∈ S → e ∈ S) :
    IsIntegrallyClosed (RS k S) := by
  refine (isIntegrallyClosed_iff (FractionRing (RS k S))).2 fun {x} hx => ?_
  obtain ⟨c, hc, H⟩ := hx.isAlmostIntegral
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := RS k S) x
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hgK : algebraMap (RS k S) (FractionRing (RS k S)) g ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  have H' : ∀ n : ℕ, g ^ n ∣ c * f ^ n := fun n => by
    obtain ⟨r, hr⟩ := H n
    refine ⟨r, IsFractionRing.injective (RS k S) (FractionRing (RS k S)) ?_⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n hgK)] at hr
    rw [map_mul, map_mul, map_pow, map_pow, mul_comm (_ ^ n)]
    exact hr.symm
  obtain ⟨h, hh⟩ : (g : PS k N) ∣ (f : PS k N) :=
    cic_PS N _ _ (c : PS k N) (fun h => hg0 (Subtype.ext h)) (fun h => hc0 (Subtype.ext h)) fun n => by
      simpa using map_dvd (RS k S).val (H' n)
  have h1 : cut (S : Set (Ex N)) h * (g : PS k N) = h * (g : PS k N) := by
    rw [← cut_mul (A := (S : Set (Ex N))) (B := (S : Set (Ex N))) (C := (S : Set (Ex N)))
      (fun a ha e => ⟨hS a ha e, fun he => S.add_mem he ha⟩) g.2 h, mul_comm h, ← hh]
    exact cut_eq_self f.2
  have h2 := mul_right_cancel₀ (fun h => hg0 (Subtype.ext h)) h1
  refine ⟨⟨h, fun e he => (mem_of_cut (A := (S : Set (Ex N))) (h2.symm ▸ he)).1⟩, ?_⟩
  rw [eq_div_iff hgK, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  rw [hh, mul_comm]; rfl
end
end TRACE216
