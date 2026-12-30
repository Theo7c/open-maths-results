import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Bezout
import Mathlib.Tactic

open Polynomial

namespace MB03

/-! ### 1. Degree bounds with integer bounds -/

/-- `A` has degree at most the integer `a` (so `A = 0` when `a < 0`). -/
def Dl (A : ℚ[X]) (a : ℤ) : Prop := ∀ n : ℕ, a < n → A.coeff n = 0

lemma Dl.mono {A : ℚ[X]} {a b : ℤ} (h : Dl A a) (hab : a ≤ b) : Dl A b :=
  fun n hn => h n (lt_of_le_of_lt hab hn)

lemma dl_zero (a : ℤ) : Dl 0 a := fun _ _ => coeff_zero _

lemma Dl.add {A B : ℚ[X]} {a : ℤ} (hA : Dl A a) (hB : Dl B a) : Dl (A + B) a := fun n hn => by
  rw [coeff_add, hA n hn, hB n hn, add_zero]

lemma Dl.neg {A : ℚ[X]} {a : ℤ} (hA : Dl A a) : Dl (-A) a := fun n hn => by
  rw [coeff_neg, hA n hn, neg_zero]

lemma Dl.sub {A B : ℚ[X]} {a : ℤ} (hA : Dl A a) (hB : Dl B a) : Dl (A - B) a := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma Dl.mul {A B : ℚ[X]} {a b : ℤ} (hA : Dl A a) (hB : Dl B b) : Dl (A * B) (a + b) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = n := by simpa using hx
  by_cases h1 : a < x.1
  · rw [hA _ h1, zero_mul]
  · rw [hB x.2 (by push_cast [← hx'] at hn; omega), mul_zero]

lemma dl_iff {A : ℚ[X]} (h0 : A ≠ 0) {a : ℤ} : Dl A a ↔ (A.natDegree : ℤ) ≤ a := by
  constructor
  · intro h
    by_contra hc
    exact h0 (leadingCoeff_eq_zero.mp (h _ (not_le.mp hc)))
  · intro h n hn
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma dl_self (A : ℚ[X]) : Dl A A.natDegree := fun n hn =>
  coeff_eq_zero_of_natDegree_lt (by omega)

lemma Dl.of_mul {A B : ℚ[X]} (h0 : A ≠ 0) {c : ℤ} (h : Dl (A * B) (A.natDegree + c)) : Dl B c := by
  by_cases hB : B = 0
  · subst hB; exact dl_zero _
  · rw [dl_iff (mul_ne_zero h0 hB), natDegree_mul h0 hB] at h
    rw [dl_iff hB]; push_cast at h; omega

lemma dl_mod (F : ℚ[X]) {B : ℚ[X]} (hB : B ≠ 0) : Dl (F % B) (B.natDegree - 1) := by
  by_cases h : F % B = 0
  · rw [h]; exact dl_zero _
  · rw [dl_iff h]
    have := natDegree_lt_natDegree h (degree_mod_lt F hB)
    omega

/-! ### 2. Bezout with degree control -/

/-- `A` is nonzero of degree exactly `a`. -/
def Full (A : ℚ[X]) (a : ℤ) : Prop := A ≠ 0 ∧ (A.natDegree : ℤ) = a

lemma bez_aux {A B : ℚ[X]} {a b c : ℤ} (hAB : IsCoprime A B) (hA : Dl A a) (hB : Full B b)
    (hc : b ≤ c + 1) {F : ℚ[X]} (hF : Dl F (a + c)) :
    ∃ V U : ℚ[X], Dl V c ∧ Dl U (a + c - b) ∧ A * V + B * U = F := by
  obtain ⟨x, y, hxy⟩ := hAB
  obtain ⟨hB0, hBb⟩ := hB
  have hV : Dl ((x * F) % B) (b - 1) := hBb ▸ dl_mod _ hB0
  have hdiv := EuclideanDomain.div_add_mod (x * F) B
  have key : B * (y * F + A * ((x * F) / B)) = F - A * ((x * F) % B) := by
    linear_combination F * hxy + A * hdiv
  refine ⟨(x * F) % B, y * F + A * ((x * F) / B), hV.mono (by omega), ?_, ?_⟩
  · apply Dl.of_mul hB0
    rw [key, hBb]
    exact (hF.mono (by omega)).sub ((hA.mul hV).mono (by omega))
  · rw [key]; ring

lemma bez {A B : ℚ[X]} {a b c : ℤ} (hAB : IsCoprime A B) (hA : Dl A a) (hB : Dl B b)
    (hf : Full A a ∨ Full B b) (hc : b ≤ c + 1) {F : ℚ[X]} (hF : Dl F (a + c)) :
    ∃ V U : ℚ[X], Dl V c ∧ Dl U (a + c - b) ∧ A * V + B * U = F := by
  rcases hf with h | h
  · obtain ⟨U, V, hU, hV, e⟩ := bez_aux (c := a + c - b) hAB.symm hB h (by omega)
      (hF.mono (by omega))
    exact ⟨V, U, hV.mono (by omega), hU, by rw [← e]; ring⟩
  · exact bez_aux hAB hA h hc hF

/-! ### 3. Making two polynomials irreducible at once (Eisenstein at two primes) -/

lemma clear (A : ℚ[X]) : ∃ d : ℤ, d ≠ 0 ∧ ∃ A' : ℤ[X], A'.map (Int.castRingHom ℚ) = C (d : ℚ) * A := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) A
  refine ⟨b, nonZeroDivisors.ne_zero hb, _, h.trans ?_⟩
  rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]

lemma eis {p : ℤ} (hp : Prime p) {N : ℕ} (hN : 1 ≤ N) {u : ℤ} (hu : ¬ p ∣ u) (H : ℤ[X])
    (hH : H.natDegree ≤ N) {F : ℚ[X]}
    (hF : F = (C u * (X ^ N + C p) + C (p ^ 2) * H).map (Int.castRingHom ℚ)) :
    Irreducible F ∧ F.natDegree = N := by
  set G : ℤ[X] := C u * (X ^ N + C p) + C (p ^ 2) * H with hG
  have hco : ∀ n, G.coeff n = u * ((if n = N then 1 else 0) + (if n = 0 then p else 0))
      + p ^ 2 * H.coeff n := by
    intro n
    simp only [hG, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  have hlead : ¬ p ∣ G.coeff N := by
    rw [hco, if_pos rfl, if_neg (by omega)]
    intro h
    apply hu
    have h2 : p ∣ p ^ 2 * H.coeff N := Dvd.intro_left (p * H.coeff N) (by ring)
    simpa using (dvd_add_left h2).mp h
  have hG0 : G.coeff N ≠ 0 := fun h => hlead (h ▸ dvd_zero p)
  have hdeg : G.natDegree = N := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hG0)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hco, if_neg (by omega), if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hc : ¬ p ∣ G.content := fun h => hlead (h.trans (content_dvd_coeff N))
  have hcp : ∀ n, G.coeff n = G.content * G.primPart.coeff n := by
    intro n
    conv_lhs => rw [G.eq_C_content_mul_primPart]
    rw [coeff_C_mul]
  have hPirr : Irreducible G.primPart := by
    refine irreducible_of_eisenstein_criterion (P := Ideal.span {p})
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) ?_ ?_ ?_ ?_ G.isPrimitive_primPart
    · rw [Ideal.mem_span_singleton, leadingCoeff, natDegree_primPart, hdeg]
      exact fun h => hlead (hcp N ▸ h.mul_left _)
    · intro n hn
      rw [Ideal.mem_span_singleton]
      have hn' : n < N := by
        have := natDegree_primPart G ▸ coe_lt_degree.mp hn
        omega
      refine (hp.dvd_or_dvd (a := G.content) ?_).resolve_left hc
      rw [← hcp, hco, if_neg (by omega)]
      split_ifs
      · exact ⟨u + p * H.coeff n, by ring⟩
      · exact ⟨p * H.coeff n, by ring⟩
    · rw [← natDegree_pos_iff_degree_pos, natDegree_primPart]; omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      have h1 : p ^ 2 ∣ G.coeff 0 := hcp 0 ▸ h.mul_left _
      rw [hco, if_neg (by omega), if_pos rfl] at h1
      have h2 := (dvd_add_left (Dvd.intro _ rfl)).mp h1
      apply hu
      have h3 : p * p ∣ p * u := by
        have e : p * u = u * (0 + p) := by ring
        rw [e, ← sq]; exact h2
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp h3
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  constructor
  · have h1 := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast G.isPrimitive_primPart).mp hPirr
    have hc0 : (G.content : ℚ) ≠ 0 := by
      have : G.content ≠ 0 := fun h => hc (h ▸ dvd_zero p)
      exact_mod_cast this
    have e : F = C (G.content : ℚ) * G.primPart.map (Int.castRingHom ℚ) := by
      rw [hF]
      conv_lhs => rw [G.eq_C_content_mul_primPart]
      simp
    rw [e]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))).mpr h1
  · rw [hF, natDegree_map_eq_of_injective hinj, hdeg]

/-- For coprime `A, B` there are an irreducible `V` of degree `c` and a `U` with `A V + B U`
irreducible of the full degree `N = a + c`. -/
lemma two_irr {A B : ℚ[X]} {a b : ℤ} (hAB : IsCoprime A B) (hA : Dl A a) (hB : Dl B b)
    (hf : Full A a ∨ Full B b) {c N : ℕ} (hc1 : 1 ≤ c) (hN1 : 1 ≤ N) (hN : (N : ℤ) = a + c)
    (hc : b ≤ c + 1) :
    ∃ V U : ℚ[X], Irreducible V ∧ V.natDegree = c ∧ Dl U (a + c - b) ∧
      Irreducible (A * V + B * U) ∧ (A * V + B * U).natDegree = N := by
  obtain ⟨V1, U1, hV1, hU1, e1⟩ := bez hAB hA hB hf hc (F := X ^ N)
    (fun n hn => by rw [coeff_X_pow, if_neg (by omega)])
  obtain ⟨V2, U2, hV2, hU2, e2⟩ := bez hAB hA hB hf hc (F := 1)
    (fun n hn => by rw [coeff_one, if_neg (by omega)])
  obtain ⟨d1, hd1, A', hA'⟩ := clear A
  obtain ⟨d2, hd2, V1', hV1'⟩ := clear V1
  obtain ⟨d3, hd3, V2', hV2'⟩ := clear V2
  set d := d1 * d2 * d3 with hd
  have hd0 : d ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hd3
  obtain ⟨p, hpd, hp⟩ := Nat.exists_infinite_primes (d.natAbs + 1)
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have big : ∀ r : ℕ, d.natAbs < r → ¬ (r : ℤ) ∣ d := fun r hr h =>
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp h)) (by omega)
  have hpq : ¬ (p : ℤ) ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp h); omega
  have hqp' : ¬ (q : ℤ) ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h); omega
  have hnd : ∀ {G : ℚ[X]} {G' : ℤ[X]} {e : ℤ} {m : ℕ}, G'.map (Int.castRingHom ℚ) = C (e : ℚ) * G →
      Dl G m → G'.natDegree ≤ m := by
    intro G G' e m h hG
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h1 := congrArg (fun P => coeff P n) h
    simp only [coeff_map, coeff_C_mul, hG n (by exact_mod_cast hn), mul_zero] at h1
    simpa using h1
  have hAX : Dl (A * (X ^ c + C (q : ℚ))) N := by
    rw [hN]
    refine hA.mul fun n hn => ?_
    rw [coeff_add, coeff_X_pow, coeff_C, if_neg (by omega), if_neg (by omega), add_zero]
  set V : ℚ[X] := C ((q : ℚ) ^ 2 * d) * (V1 + C (p : ℚ) * V2) + C ((p : ℚ) ^ 2 * d) * (X ^ c + C (q : ℚ))
    with hVdef
  set U : ℚ[X] := C ((q : ℚ) ^ 2 * d) * (U1 + C (p : ℚ) * U2) with hUdef
  have hCdl : ∀ {G : ℚ[X]} {m : ℤ} (z : ℚ), Dl G m → Dl (C z * G) m := by
    intro G m z h n hn
    rw [coeff_C_mul, h n hn, mul_zero]
  have eV : V = (C ((p : ℤ) ^ 2 * d) * (X ^ c + C (q : ℤ)) + C ((q : ℤ) ^ 2) *
      (C (d1 * d3) * V1' + C (d1 * d2 * p) * V2')).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hV1', hV2']
    simp only [hVdef, hd, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, C_mul, C_pow]
    ring
  have eF : A * V + B * U = (C ((q : ℤ) ^ 2 * d) * (X ^ N + C (p : ℤ)) + C ((p : ℤ) ^ 2) *
      (C (d2 * d3) * A' * (X ^ c + C (q : ℤ)))).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hA']
    simp only [hVdef, hUdef, hd, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, C_mul, C_pow]
    linear_combination (C (q : ℚ) ^ 2 * (C (d1 : ℚ) * C (d2 : ℚ) * C (d3 : ℚ))) * e1
      + (C (q : ℚ) ^ 2 * (C (d1 : ℚ) * C (d2 : ℚ) * C (d3 : ℚ)) * C (p : ℚ)) * e2
  have nV := eis hqZ hc1 (u := (p : ℤ) ^ 2 * d)
    (fun h => (hqZ.dvd_or_dvd h).elim (fun h => hqp' (hqZ.dvd_of_dvd_pow h)) (big q (by omega))) _
    (hnd (e := d) (G := V1 + C (p : ℚ) * V2) (by
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hV1', hV2']
      simp only [hd, eq_intCast, Int.cast_mul, Int.cast_natCast, C_mul]
      ring) (hV1.add (hCdl _ hV2))) eV
  have nF := eis hpZ hN1 (u := (q : ℤ) ^ 2 * d)
    (fun h => (hpZ.dvd_or_dvd h).elim (fun h => hpq (hpZ.dvd_of_dvd_pow h)) (big p (by omega))) _
    (hnd (e := d) (G := A * (X ^ c + C (q : ℚ))) (by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hA']
      simp only [hd, eq_intCast, Int.cast_mul, Int.cast_natCast, C_mul]
      ring) hAX) eF
  exact ⟨V, U, nV.1, nV.2, hCdl _ (hU1.add (hCdl _ hU2)), nF.1, nF.2⟩

end MB03
