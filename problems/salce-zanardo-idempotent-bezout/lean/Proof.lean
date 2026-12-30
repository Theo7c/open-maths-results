import Poly
import Statement

open Polynomial

namespace MB03

/-! ### 4. The denominators `S`, the field `K = ℚ(X)` and its graded pieces `O d` -/

/-- Nonzero polynomials all of whose divisors have even degree. -/
def S (s : ℚ[X]) : Prop := s ≠ 0 ∧ ∀ d, d ∣ s → Even d.natDegree

lemma S.one : S 1 := ⟨one_ne_zero, fun d hd => by
  rw [natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)]; exact Even.zero⟩

lemma S.mul {s t : ℚ[X]} (hs : S s) (ht : S t) : S (s * t) := by
  refine ⟨mul_ne_zero hs.1 ht.1, fun d hd => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [natDegree_mul (ne_zero_of_dvd_ne_zero hs.1 ha) (ne_zero_of_dvd_ne_zero ht.1 hb)]
  exact (hs.2 a ha).add (ht.2 b hb)

lemma S.dvd {s d : ℚ[X]} (hs : S s) (hd : d ∣ s) : S d :=
  ⟨ne_zero_of_dvd_ne_zero hs.1 hd, fun e he => hs.2 e (he.trans hd)⟩

lemma S.pow {s : ℚ[X]} (hs : S s) (n : ℕ) : S (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact S.one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

lemma S.irr {f : ℚ[X]} (hf : Irreducible f) (he : Even f.natDegree) : S f := by
  refine ⟨hf.ne_zero, fun d hd => ?_⟩
  obtain ⟨e, rfl⟩ := hd
  have hd0 := left_ne_zero_of_mul hf.ne_zero
  have he0 := right_ne_zero_of_mul hf.ne_zero
  rcases hf.isUnit_or_isUnit rfl with h | h
  · rw [natDegree_eq_zero_of_isUnit h]; exact Even.zero
  · rwa [natDegree_mul hd0 he0, natDegree_eq_zero_of_isUnit h, add_zero] at he

lemma exists_q : ∃ q : ℚ[X], S q ∧ q.natDegree = 2 := by
  have h := eis (p := 2) Int.prime_two (N := 2) (by norm_num) (u := 1) (by norm_num) 0 (by simp) rfl
  exact ⟨_, S.irr h.1 (by rw [h.2]; exact even_two), h.2⟩

abbrev K := FractionRing ℚ[X]

noncomputable abbrev ι : ℚ[X] →+* K := algebraMap ℚ[X] K

lemma ι_inj : Function.Injective ι := IsFractionRing.injective _ _

lemma ι_ne {f : ℚ[X]} (h : f ≠ 0) : ι f ≠ 0 := fun h' => h (ι_inj (h'.trans (map_zero ι).symm))

/-- `O d`: fractions `f / s` with `s ∈ S` and `deg f ≤ deg s + d`. -/
def O (d : ℤ) (z : K) : Prop :=
  ∃ f s : ℚ[X], S s ∧ Dl f (s.natDegree + d) ∧ z * ι s = ι f

lemma S.nd {s t : ℚ[X]} (hs : S s) (ht : S t) :
    ((s * t).natDegree : ℤ) = s.natDegree + t.natDegree := by
  rw [natDegree_mul hs.1 ht.1]; push_cast; rfl

lemma O.to {a b : ℤ} {z : K} (h : O a z) (hab : a ≤ b) : O b z := by
  obtain ⟨f, s, hs, hf, e⟩ := h
  exact ⟨f, s, hs, hf.mono (by omega), e⟩

lemma O.mul {a b : ℤ} {z w : K} (hz : O a z) (hw : O b w) : O (a + b) (z * w) := by
  obtain ⟨f, s, hs, hf, e⟩ := hz
  obtain ⟨g, r, hr, hg, e'⟩ := hw
  refine ⟨f * g, s * r, hs.mul hr, (hf.mul hg).mono (by rw [hs.nd hr]; omega), ?_⟩
  rw [map_mul, map_mul, ← e, ← e']; ring

lemma O.common {a b : ℤ} {z w : K} (hz : O a z) (hw : O b w) :
    ∃ f g s : ℚ[X], S s ∧ Dl f (s.natDegree + a) ∧ Dl g (s.natDegree + b) ∧
      z * ι s = ι f ∧ w * ι s = ι g := by
  obtain ⟨f, s, hs, hf, e⟩ := hz
  obtain ⟨g, r, hr, hg, e'⟩ := hw
  refine ⟨f * r, g * s, s * r, hs.mul hr, (hf.mul (dl_self r)).mono (by rw [hs.nd hr]; omega),
    (hg.mul (dl_self s)).mono (by rw [hs.nd hr]; omega), ?_, ?_⟩
  · rw [map_mul, map_mul, ← e]; ring
  · rw [map_mul, map_mul, ← e']; ring

lemma O.add {a : ℤ} {z w : K} (hz : O a z) (hw : O a w) : O a (z + w) := by
  obtain ⟨f, g, s, hs, hf, hg, e, e'⟩ := hz.common hw
  exact ⟨f + g, s, hs, hf.add hg, by rw [map_add, ← e, ← e']; ring⟩

lemma O.neg {a : ℤ} {z : K} (hz : O a z) : O a (-z) := by
  obtain ⟨f, s, hs, hf, e⟩ := hz
  exact ⟨-f, s, hs, hf.neg, by rw [map_neg, ← e]; ring⟩

lemma O.sub {a : ℤ} {z w : K} (hz : O a z) (hw : O a w) : O a (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

lemma O.poly {f : ℚ[X]} {a : ℤ} (hf : Dl f a) : O a (ι f) :=
  ⟨f, 1, S.one, hf.mono (by simp), by simp⟩

lemma O.zero (a : ℤ) : O a 0 := by simpa using O.poly (dl_zero a)

lemma O.one : O 0 1 := by simpa using O.poly (dl_self (1 : ℚ[X]))

/-- The fraction `f / s`. -/
lemma O.mk {f s : ℚ[X]} {a : ℤ} (hs : S s) (hf : Dl f (s.natDegree + a)) : O a (ι f / ι s) :=
  ⟨f, s, hs, hf, div_mul_cancel₀ _ (ι_ne hs.1)⟩

/-- The ring of the counterexample. -/
def R : Subring K where
  carrier := {z | O 0 z}
  mul_mem' h h' := (O.mul h h').to (by omega)
  one_mem' := O.one
  add_mem' h h' := O.add h h'
  zero_mem' := O.zero 0
  neg_mem' h := O.neg h

/-! ### 5. Stable range one, in graded form -/

lemma gcd_pair {f g : ℚ[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    ∃ d A B : ℚ[X], d ≠ 0 ∧ f = d * A ∧ g = d * B ∧ IsCoprime A B := by
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_right f g
  have hd : EuclideanDomain.gcd f g ≠ 0 := by
    intro h0
    rw [EuclideanDomain.gcd_eq_zero_iff] at h0
    tauto
  refine ⟨_, A, B, hd, hA, hB, EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
  apply mul_left_cancel₀ hd
  have := EuclideanDomain.gcd_eq_gcd_ab f g
  linear_combination -this - EuclideanDomain.gcdA f g * hA - EuclideanDomain.gcdB f g * hB

lemma not_full {A : ℚ[X]} {a : ℤ} (h : Dl A a) (hf : ¬ Full A a) : Dl A (a - 1) := by
  by_cases h0 : A = 0
  · subst h0; exact dl_zero _
  · rw [dl_iff h0] at h ⊢
    have : (A.natDegree : ℤ) ≠ a := fun e => hf ⟨h0, e⟩
    omega

lemma srK {a b : ℤ} {z w P Q : K} (hz : O a z) (hw : O b w) (hP : O (-a) P) (hQ : O (-b) Q)
    (h1 : P * z + Q * w = 1) (k : ℕ) :
    ∃ (t : K) (δ F σ : ℚ[X]), O (a - b) t ∧ S δ ∧ S σ ∧ Irreducible F ∧ k ≤ F.natDegree ∧
      (δ.natDegree + F.natDegree : ℤ) = σ.natDegree + a ∧ (z + t * w) * ι σ = ι (δ * F) := by
  obtain ⟨f, g, s, hs, hf, hg, ef, eg⟩ := hz.common hw
  obtain ⟨f', g', s', hs', hf', hg', ef', eg'⟩ := hP.common hQ
  have hsum : f * f' + g * g' = s * s' := by
    apply ι_inj
    simp only [map_add, map_mul, ← ef, ← eg, ← ef', ← eg']
    linear_combination ι s * ι s' * h1
  have hne : f ≠ 0 ∨ g ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hsum
    exact mul_ne_zero hs.1 hs'.1 (by rw [← hsum]; ring)
  obtain ⟨d, A, B, hd, rfl, rfl, hAB⟩ := gcd_pair hne
  have hdS : S d := (hs.mul hs').dvd ⟨A * f' + B * g', by rw [← hsum]; ring⟩
  set e : ℤ := (d.natDegree : ℤ)
  have hA : Dl A (s.natDegree + a - e) := Dl.of_mul hd (hf.mono (by omega))
  have hB : Dl B (s.natDegree + b - e) := Dl.of_mul hd (hg.mono (by omega))
  have hfull : Full A (s.natDegree + a - e) ∨ Full B (s.natDegree + b - e) := by
    by_contra hc
    push Not at hc
    have h2 : Dl (A * f' + B * g') (s.natDegree + s'.natDegree - e - 1) :=
      (((not_full hA hc.1).mul hf').mono (by omega)).add
        (((not_full hB hc.2).mul hg').mono (by omega))
    have h3 : d * (A * f' + B * g') = s * s' := by rw [← hsum]; ring
    have h4 := (dl_self d).mul h2
    rw [h3, dl_iff (hs.mul hs').1, hs.nd hs'] at h4
    omega
  set a1 := (s.natDegree : ℤ) + a - e
  set b1 := (s.natDegree : ℤ) + b - e
  set c : ℕ := 2 * (a1.natAbs + b1.natAbs + k + 1) with hc
  obtain ⟨V, U, hV, dV, hU, hF, dF⟩ := two_irr hAB hA hB hfull (c := c) (N := (a1 + c).toNat)
    (by omega) (by omega) (by omega) (by omega)
  have hVS : S V := S.irr hV (by rw [dV, hc]; exact even_two_mul _)
  refine ⟨ι U / ι V, d, A * V + B * U, s * V, O.mk hVS (hU.mono (by omega)), hdS, hs.mul hVS, hF,
    by omega, by rw [hs.nd hVS]; omega, ?_⟩
  have hV0 := ι_ne hVS.1
  simp only [map_mul, map_add] at ef eg ⊢
  field_simp
  linear_combination ι V * ef + ι U * eg

lemma srK_unit {a b : ℤ} {z w P Q : K} (ha : Even a) (hz : O a z) (hw : O b w) (hP : O (-a) P)
    (hQ : O (-b) Q) (h1 : P * z + Q * w = 1) :
    ∃ t e' : K, O (a - b) t ∧ O (-a) e' ∧ (z + t * w) * e' = 1 := by
  obtain ⟨t, δ, F, σ, ht, hδ, hσ, hF, -, hdeg, e⟩ := srK hz hw hP hQ h1 0
  have h1 := hδ.2 δ dvd_rfl
  have h2 := hσ.2 σ dvd_rfl
  have hFS : S F := S.irr hF (by
    rw [Nat.even_iff] at h1 h2 ⊢; rw [Int.even_iff] at ha; omega)
  have hS := hδ.mul hFS
  refine ⟨t, ι σ / ι (δ * F), ht, O.mk hS ((dl_self σ).mono (by rw [hδ.nd hFS]; omega)), ?_⟩
  rw [← mul_div_assoc, e, div_self (ι_ne hS.1)]

/-- An element with a large irreducible numerator is coprime to `γ`. -/
lemma cop {a b : ℤ} {y : K} {G s δ F σ : ℚ[X]} (hs : S s) (hG : Dl G (s.natDegree + a))
    (hG0 : G ≠ 0) (hδ : S δ) (hF : Irreducible F) (hlt : G.natDegree < F.natDegree)
    (hdeg : (δ.natDegree + F.natDegree : ℤ) = σ.natDegree + b) (hy : y * ι σ = ι (δ * F)) :
    ∃ P Q : K, O (-a) P ∧ O (-b) Q ∧ P * (ι G / ι s) + Q * y = 1 := by
  obtain ⟨q, hq, dq⟩ := exists_q
  have hco : IsCoprime G F := by
    refine ((Irreducible.coprime_iff_not_dvd hF).mpr fun h => ?_).symm
    exact absurd (natDegree_le_of_dvd h hG0) (by omega)
  set m : ℕ := s.natDegree + a.natAbs + F.natDegree
  have hqm : ((q ^ m).natDegree : ℤ) = 2 * m := by rw [natDegree_pow, dq]; push_cast; ring
  obtain ⟨V, U, hV, hU, e⟩ := bez (c := 2 * m - (s.natDegree + a)) hco hG (dl_self F)
    (Or.inr ⟨hF.ne_zero, rfl⟩) (by omega) (F := q ^ m) ((dl_self _).mono (by omega))
  have hqS := hq.pow m
  refine ⟨ι (s * V) / ι (q ^ m), ι (σ * U) / ι (δ * q ^ m),
    O.mk hqS (((dl_self s).mul hV).mono (by omega)),
    O.mk (hδ.mul hqS) (((dl_self σ).mul hU).mono (by rw [hδ.nd hqS]; omega)), ?_⟩
  have h1 := ι_ne hqS.1
  have h2 := ι_ne hδ.1
  have h3 := ι_ne hs.1
  have e2 := congrArg ι e
  simp only [map_mul, map_add] at hy e2 ⊢
  field_simp
  linear_combination ι U * hy + ι δ * e2

/-! ### 6. Three idempotents -/

lemma core {i j : ℤ} {u1 u2 v1 v2 w1 w2 x1 x2 γ : K} (hu1 : O i u1) (hu2 : O i u2) (hv1 : O j v1)
    (hv2 : O j v2) (hw1 : O (-i) w1) (hw2 : O (-i) w2) (hx1 : O (-j) x1) (hx2 : O (-j) x2)
    (hγ : O (-i - j) γ) (hγ0 : γ ≠ 0) (hwu : w1 * u1 + w2 * u2 = 1) (hvx : v1 * x1 + v2 * x2 = 1) :
    ∃ r1 r2 b1 b2 c1 c2 : K, O (-i) r1 ∧ O (-i) r2 ∧ O (-j) b1 ∧ O (-j) b2 ∧ O j c1 ∧ O j c2 ∧
      r1 * u1 + r2 * u2 = 1 ∧ c1 * b1 + c2 * b2 = 1 ∧ r1 * b1 + r2 * b2 = γ ∧
      c1 * x1 + c2 * x2 = 1 := by
  obtain ⟨G, s, hs, hG, eG⟩ := hγ
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at eG
    exact (mul_ne_zero hγ0 (ι_ne hs.1)) eG
  have hγ' : γ = ι G / ι s := by rw [← eG, mul_div_cancel_right₀ _ (ι_ne hs.1)]
  have hγ : O (-i - j) γ := ⟨G, s, hs, hG, eG⟩
  have hδ : O (i - j) (u1 * x2 - u2 * x1) :=
    ((hu1.mul hx2).to (by omega)).sub ((hu2.mul hx1).to (by omega))
  have hP0 : O (i + j) (v1 * u1 + v2 * u2) :=
    ((hv1.mul hu1).to (by omega)).add ((hv2.mul hu2).to (by omega))
  obtain ⟨t, δ', F, σ, ht, hδ', hσ, hF, hk, hdeg, ey⟩ := srK (a := -i - j) (b := i - j)
    (z := w1 * x1 + w2 * x2) (w := u1 * x2 - u2 * x1) (P := v1 * u1 + v2 * u2)
    (Q := v2 * w1 - v1 * w2)
    (((hw1.mul hx1).to (by omega)).add ((hw2.mul hx2).to (by omega))) hδ
    (hP0.to (by omega))
    (((hv2.mul hw1).to (by omega)).sub ((hv1.mul hw2).to (by omega)))
    (by linear_combination hvx + (v1 * x1 + v2 * x2) * hwu) (G.natDegree + 1)
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = w1 - t * u2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = w2 + t * u1 := ⟨_, rfl⟩
  have or1 : O (-i) r1 := hr1 ▸ hw1.sub ((ht.mul hu2).to (by omega))
  have or2 : O (-i) r2 := hr2 ▸ hw2.add ((ht.mul hu1).to (by omega))
  have hru : r1 * u1 + r2 * u2 = 1 := by rw [hr1, hr2]; linear_combination hwu
  have ey' : (r1 * x1 + r2 * x2) * ι σ = ι (δ' * F) := by
    rw [← ey, hr1, hr2]; ring
  have oy : O (-i - j) (r1 * x1 + r2 * x2) :=
    ((or1.mul hx1).to (by omega)).add ((or2.mul hx2).to (by omega))
  obtain ⟨P1, Q1, hP1, hQ1, e1⟩ := cop hs hG hG0 hδ' hF (by omega) hdeg ey'
  rw [← hγ'] at e1
  have oQ0 : O (j - i) (v2 * r1 - v1 * r2) :=
    ((hv2.mul or1).to (by omega)).sub ((hv1.mul or2).to (by omega))
  have e0 : (v1 * u1 + v2 * u2) * (r1 * x1 + r2 * x2)
      + (v2 * r1 - v1 * r2) * (u1 * x2 - u2 * x1) = 1 := by
    linear_combination hvx + (v1 * x1 + v2 * x2) * hru
  obtain ⟨h, e', oh, oe', he⟩ := srK_unit (a := -2 * j) (b := -i - j)
    (z := γ * (u1 * x2 - u2 * x1)) (w := r1 * x1 + r2 * x2)
    (P := (v2 * r1 - v1 * r2) * P1)
    (Q := (v2 * r1 - v1 * r2) * (u1 * x2 - u2 * x1) * Q1 + (v1 * u1 + v2 * u2))
    (by rw [neg_mul]; exact (even_two_mul j).neg) ((hγ.mul hδ).to (by omega)) oy
    ((oQ0.mul hP1).to (by omega))
    ((((oQ0.mul hδ).mul hQ1).to (by omega)).add (hP0.to (by omega)))
    (by linear_combination (v2 * r1 - v1 * r2) * (u1 * x2 - u2 * x1) * e1 + e0)
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = γ * u1 + h * r2 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = γ * u2 - h * r1 := ⟨_, rfl⟩
  have ob1 : O (-j) b1 := hb1 ▸ ((hγ.mul hu1).to (by omega)).add ((oh.mul or2).to (by omega))
  have ob2 : O (-j) b2 := hb2 ▸ ((hγ.mul hu2).to (by omega)).sub ((oh.mul or1).to (by omega))
  have hdet : (b1 * x2 - b2 * x1) * e' = 1 := by
    rw [← he, hb1, hb2]; ring
  refine ⟨r1, r2, b1, b2, e' * (x2 - b2), e' * (b1 - x1), or1, or2, ob1, ob2,
    (oe'.mul (hx2.sub ob2)).to (by omega), (oe'.mul (ob1.sub hx1)).to (by omega), hru, ?_, ?_, ?_⟩
  · linear_combination hdet
  · rw [hb1, hb2]; linear_combination γ * hru
  · linear_combination hdet

/-! ### 7. Rank one factorisation of a singular matrix -/

lemma rank_one {f11 f12 f21 f22 : ℚ[X]} (hdet : f11 * f22 = f12 * f21)
    (h0 : ¬ (f11 = 0 ∧ f12 = 0 ∧ f21 = 0 ∧ f22 = 0)) :
    ∃ g u1 u2 v1 v2 : ℚ[X], g ≠ 0 ∧ IsCoprime u1 u2 ∧ IsCoprime v1 v2 ∧ f11 = g * u1 * v1 ∧
      f12 = g * u1 * v2 ∧ f21 = g * u2 * v1 ∧ f22 = g * u2 * v2 := by
  have key : ∃ h k v1 v2 : ℚ[X], IsCoprime v1 v2 ∧ f11 = h * v1 ∧ f12 = h * v2 ∧ f21 = k * v1 ∧
      f22 = k * v2 := by
    by_cases h1 : f11 ≠ 0 ∨ f12 ≠ 0
    · obtain ⟨h, v1, v2, hh, rfl, rfl, x, y, hxy⟩ := gcd_pair h1
      have hc : v1 * f22 = v2 * f21 := mul_left_cancel₀ hh (by linear_combination hdet)
      exact ⟨h, x * f21 + y * f22, v1, v2, ⟨x, y, hxy⟩, rfl, rfl,
        by linear_combination -f21 * hxy - y * hc, by linear_combination -f22 * hxy + x * hc⟩
    · push Not at h1
      obtain ⟨k, v1, v2, hk, e1, e2, hv⟩ := gcd_pair (f := f21) (g := f22) (by tauto)
      exact ⟨0, k, v1, v2, hv, by simp [h1.1], by simp [h1.2], e1, e2⟩
  obtain ⟨h, k, v1, v2, hv, rfl, rfl, rfl, rfl⟩ := key
  have hne : h ≠ 0 ∨ k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (by simp [hc.1, hc.2])
  obtain ⟨g, u1, u2, hg, rfl, rfl, hu⟩ := gcd_pair hne
  exact ⟨g, u1, u2, v1, v2, hg, hu, hv, rfl, rfl, rfl, rfl⟩

lemma exists_full {A B : ℚ[X]} (h : IsCoprime A B) :
    ∃ i : ℕ, Dl A i ∧ Dl B i ∧ (Full A i ∨ Full B i) := by
  refine ⟨max A.natDegree B.natDegree, (dl_self A).mono (by simp), (dl_self B).mono (by simp), ?_⟩
  by_cases hA : A = 0
  · subst hA
    have hB : B ≠ 0 := by rintro rfl; exact not_isCoprime_zero_zero h
    exact Or.inr ⟨hB, by simp⟩
  · by_cases hB : B = 0
    · subst hB; exact Or.inl ⟨hA, by simp⟩
    · rcases le_total A.natDegree B.natDegree with h | h
      · exact Or.inr ⟨hB, by rw [max_eq_right h]⟩
      · exact Or.inl ⟨hA, by rw [max_eq_left h]⟩

lemma dual {A B : ℚ[X]} {i : ℕ} (h : IsCoprime A B) (hA : Dl A i) (hB : Dl B i)
    (hf : Full A i ∨ Full B i) :
    ∃ w1 w2 : K, O (-i) w1 ∧ O (-i) w2 ∧ w1 * ι A + w2 * ι B = 1 := by
  obtain ⟨q, hq, dq⟩ := exists_q
  have hqi : ((q ^ i).natDegree : ℤ) = 2 * i := by rw [natDegree_pow, dq]; push_cast; ring
  obtain ⟨V, U, hV, hU, e⟩ := bez (c := i) h hA hB hf (by omega) (F := q ^ i)
    ((dl_self _).mono (by omega))
  refine ⟨ι V / ι (q ^ i), ι U / ι (q ^ i), O.mk (hq.pow i) (hV.mono (by omega)),
    O.mk (hq.pow i) (hU.mono (by omega)), ?_⟩
  have h1 := ι_ne (hq.pow i).1
  have e2 := congrArg ι e
  simp only [map_mul, map_add] at e2
  field_simp
  linear_combination e2

lemma factor {m11 m12 m21 m22 : K} (h11 : O 0 m11) (h12 : O 0 m12) (h21 : O 0 m21) (h22 : O 0 m22)
    (hdet : m11 * m22 - m12 * m21 = 0) (h0 : ¬ (m11 = 0 ∧ m12 = 0 ∧ m21 = 0 ∧ m22 = 0)) :
    ∃ (i j : ℤ) (u1 u2 v1 v2 w1 w2 x1 x2 γ : K), O i u1 ∧ O i u2 ∧ O j v1 ∧ O j v2 ∧
      O (-i) w1 ∧ O (-i) w2 ∧ O (-j) x1 ∧ O (-j) x2 ∧ O (-i - j) γ ∧ γ ≠ 0 ∧
      w1 * u1 + w2 * u2 = 1 ∧ v1 * x1 + v2 * x2 = 1 ∧
      m11 = γ * u1 * v1 ∧ m12 = γ * u1 * v2 ∧ m21 = γ * u2 * v1 ∧ m22 = γ * u2 * v2 := by
  obtain ⟨f1, f2, s, hs, d1, d2, e1, e2⟩ := h11.common h12
  obtain ⟨f3, f4, r, hr, d3, d4, e3, e4⟩ := h21.common h22
  have hs0 := ι_ne hs.1
  have hr0 := ι_ne hr.1
  have hn : ((s * r).natDegree : ℤ) = s.natDegree + r.natDegree := hs.nd hr
  have z : ∀ {m : K} {f p : ℚ[X]}, S p → m * ι p = ι f → f = 0 → m = 0 := by
    intro m f p hp e hf
    rw [hf, map_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (ι_ne hp.1)
  obtain ⟨g, u1, u2, v1, v2, hg, hu, hv, k1, k2, k3, k4⟩ :=
    rank_one (f11 := f1 * r) (f12 := f2 * r) (f21 := f3 * s) (f22 := f4 * s)
      (by
        apply ι_inj
        simp only [map_mul, ← e1, ← e2, ← e3, ← e4]
        linear_combination ι s ^ 2 * ι r ^ 2 * hdet)
      (by
        rintro ⟨a1, a2, a3, a4⟩
        exact h0 ⟨z hs e1 ((mul_eq_zero.mp a1).resolve_right hr.1),
          z hs e2 ((mul_eq_zero.mp a2).resolve_right hr.1),
          z hr e3 ((mul_eq_zero.mp a3).resolve_right hs.1),
          z hr e4 ((mul_eq_zero.mp a4).resolve_right hs.1)⟩)
  obtain ⟨i, hui1, hui2, hfu⟩ := exists_full hu
  obtain ⟨j, hvj1, hvj2, hfv⟩ := exists_full hv
  obtain ⟨w1, w2, hw1, hw2, hwu⟩ := dual hu hui1 hui2 hfu
  obtain ⟨x1, x2, hx1, hx2, hxv⟩ := dual hv hvj1 hvj2 hfv
  have D1 : Dl (g * u1 * v1) (s * r).natDegree := k1 ▸ (d1.mul (dl_self r)).mono (by omega)
  have D2 : Dl (g * u1 * v2) (s * r).natDegree := k2 ▸ (d2.mul (dl_self r)).mono (by omega)
  have D3 : Dl (g * u2 * v1) (s * r).natDegree := k3 ▸ (d3.mul (dl_self s)).mono (by omega)
  have D4 : Dl (g * u2 * v2) (s * r).natDegree := k4 ▸ (d4.mul (dl_self s)).mono (by omega)
  have cancel : ∀ {a b : ℚ[X]}, Full a i → Full b j → Dl (g * a * b) (s * r).natDegree →
      Dl g ((s * r).natDegree + (-i - j)) := by
    intro a b ha hb h
    apply Dl.of_mul ha.1
    apply Dl.of_mul hb.1
    rw [show b * (a * g) = g * a * b by ring]
    exact h.mono (by rw [ha.2, hb.2]; omega)
  have hgd : Dl g ((s * r).natDegree + (-i - j)) := by
    rcases hfu with a | a <;> rcases hfv with b | b
    · exact cancel a b D1
    · exact cancel a b D2
    · exact cancel a b D3
    · exact cancel a b D4
  have hsr := ι_ne (hs.mul hr).1
  refine ⟨i, j, ι u1, ι u2, ι v1, ι v2, w1, w2, x1, x2, ι g / ι (s * r), O.poly hui1, O.poly hui2,
    O.poly hvj1, O.poly hvj2, hw1, hw2, hx1, hx2, O.mk (hs.mul hr) hgd,
    div_ne_zero (ι_ne hg) hsr, hwu, by linear_combination hxv, ?_, ?_, ?_, ?_⟩
  · have := congrArg ι k1
    simp only [map_mul] at this ⊢
    field_simp
    linear_combination this + ι r * e1
  · have := congrArg ι k2
    simp only [map_mul] at this ⊢
    field_simp
    linear_combination this + ι r * e2
  · have := congrArg ι k3
    simp only [map_mul] at this ⊢
    field_simp
    linear_combination this + ι s * e3
  · have := congrArg ι k4
    simp only [map_mul] at this ⊢
    field_simp
    linear_combination this + ι s * e4

/-- Every singular `2 × 2` matrix over `R` is a product of idempotents: three of rank one if it is nonzero, the factor `0` if it is zero. -/
lemma id2 (M : Matrix (Fin 2) (Fin 2) R) (hM : M.det = 0) :
    ∃ L : List (Matrix (Fin 2) (Fin 2) R), (∀ P ∈ L, IsIdempotentElem P) ∧ L.prod = M := by
  by_cases h0 : M = 0
  · exact ⟨[0], by simp [IsIdempotentElem], by simp [h0]⟩
  have hdet : (M 0 0 : K) * M 1 1 - M 0 1 * M 1 0 = 0 := by
    rw [Matrix.det_fin_two] at hM
    exact_mod_cast congrArg (Subtype.val) hM
  obtain ⟨i, j, u1, u2, v1, v2, w1, w2, x1, x2, γ, hu1, hu2, hv1, hv2, hw1, hw2, hx1, hx2, hγ, hγ0,
    hwu, hvx, m1, m2, m3, m4⟩ := factor (M 0 0).2 (M 0 1).2 (M 1 0).2 (M 1 1).2 hdet (by
      rintro ⟨a1, a2, a3, a4⟩
      apply h0
      ext a b
      fin_cases a <;> fin_cases b
      · exact a1
      · exact a2
      · exact a3
      · exact a4)
  obtain ⟨r1, r2, b1, b2, c1, c2, hr1, hr2, hb1, hb2, hc1, hc2, E1, E2, E3, E4⟩ :=
    core hu1 hu2 hv1 hv2 hw1 hw2 hx1 hx2 hγ hγ0 hwu hvx
  have mem : ∀ {k : ℤ} {y z : K}, O k y → O (-k) z → y * z ∈ R := fun h h' =>
    (h.mul h').to (by omega)
  have mem' : ∀ {k : ℤ} {y z : K}, O (-k) y → O k z → y * z ∈ R := fun h h' =>
    (h.mul h').to (by omega)
  let P1 : Matrix (Fin 2) (Fin 2) R :=
    !![⟨u1 * r1, mem hu1 hr1⟩, ⟨u1 * r2, mem hu1 hr2⟩; ⟨u2 * r1, mem hu2 hr1⟩, ⟨u2 * r2, mem hu2 hr2⟩]
  let P2 : Matrix (Fin 2) (Fin 2) R :=
    !![⟨b1 * c1, mem' hb1 hc1⟩, ⟨b1 * c2, mem' hb1 hc2⟩;
       ⟨b2 * c1, mem' hb2 hc1⟩, ⟨b2 * c2, mem' hb2 hc2⟩]
  let P3 : Matrix (Fin 2) (Fin 2) R :=
    !![⟨x1 * v1, mem' hx1 hv1⟩, ⟨x1 * v2, mem' hx1 hv2⟩;
       ⟨x2 * v1, mem' hx2 hv1⟩, ⟨x2 * v2, mem' hx2 hv2⟩]
  refine ⟨[P1, P2, P3], ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp only [P1, P2, P3, Matrix.mul_apply, Fin.sum_univ_two, Subring.coe_add, Subring.coe_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination u1 * r1 * E1
    · linear_combination u1 * r2 * E1
    · linear_combination u2 * r1 * E1
    · linear_combination u2 * r2 * E1
    · linear_combination b1 * c1 * E2
    · linear_combination b1 * c2 * E2
    · linear_combination b2 * c1 * E2
    · linear_combination b2 * c2 * E2
    · linear_combination x1 * v1 * hvx
    · linear_combination x1 * v2 * hvx
    · linear_combination x2 * v1 * hvx
    · linear_combination x2 * v2 * hvx
  · rw [List.prod_cons, List.prod_cons, List.prod_singleton]
    have T : ∀ u v : K, u * (r1 * b1 + r2 * b2) * (c1 * x1 + c2 * x2) * v = γ * u * v := by
      intro u v; rw [E3, E4]; ring
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [P1, P2, P3, Matrix.mul_apply, Fin.sum_univ_two, Subring.coe_add, Subring.coe_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [m1, ← T]; ring
    · rw [m2, ← T]; ring
    · rw [m3, ← T]; ring
    · rw [m4, ← T]; ring

/-! ### 8. `R` is not Bezout -/

lemma no_generator {r w : K} (hr : O 0 r) (hXr : O 0 (ι X * r)) (hw : O 1 w) (h : r * w = 1) :
    False := by
  obtain ⟨A, s, hs, hA, eA⟩ := hr
  obtain ⟨T, s', hs', hT, eT⟩ := hXr
  obtain ⟨C, p, hp, hC, eC⟩ := hw
  have e1 : A * C = s * p := by
    apply ι_inj
    simp only [map_mul, ← eA, ← eC]
    linear_combination ι s * ι p * h
  have e2 : X * A * s' = T * s := by
    apply ι_inj
    simp only [map_mul, ← eA, ← eT]
    ring
  have hsp := hs.mul hp
  have hA' : S A := hsp.dvd (Dvd.intro _ e1)
  have hC' : S C := hsp.dvd (Dvd.intro_left _ e1)
  have h1 := hA'.nd hC'
  rw [e1, hs.nd hp] at h1
  rw [dl_iff hC'.1] at hC
  have h2 := hT.mul (dl_self s)
  rw [← e2, dl_iff (mul_ne_zero (mul_ne_zero X_ne_zero hA'.1) hs'.1),
    natDegree_mul (mul_ne_zero X_ne_zero hA'.1) hs'.1, natDegree_mul X_ne_zero hA'.1,
    natDegree_X] at h2
  have p1 := Nat.even_iff.mp (hA'.2 A dvd_rfl)
  have p2 := Nat.even_iff.mp (hs.2 s dvd_rfl)
  push_cast at h2
  omega

lemma not_bezout : ¬ IsBezout R := by
  intro hB
  obtain ⟨q, hq, dq⟩ := exists_q
  have hq0 := ι_ne hq.1
  let a : R := ⟨ι 1 / ι q, O.mk hq ((dl_self 1).mono (by rw [natDegree_one]; omega))⟩
  let b : R := ⟨ι X / ι q, O.mk hq ((dl_self X).mono (by rw [natDegree_X]; omega))⟩
  obtain ⟨h, hh⟩ := (hB.isPrincipal_of_FG (Ideal.span {a, b}) ⟨{a, b}, by simp⟩).principal
  have hh' : Ideal.span {a, b} = Ideal.span {h} := hh
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hh' ▸ Ideal.subset_span (by simp) : a ∈ Ideal.span {h})
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hh' ▸ Ideal.subset_span (by simp) : b ∈ Ideal.span {h})
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp
    (hh' ▸ Ideal.mem_span_singleton_self h : h ∈ Ideal.span {a, b})
  have k1 : ι 1 / ι q = (h : K) * r := congrArg Subtype.val hr
  have k2 : ι X / ι q = (h : K) * t := congrArg Subtype.val ht
  have k3 : (α : K) * (ι 1 / ι q) + β * (ι X / ι q) = h := congrArg Subtype.val hαβ
  rw [map_one] at k1 k3
  have hne : (h : K) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at k1
    exact one_div_ne_zero hq0 k1
  have hX : ι X * (r : K) = t := by
    apply mul_left_cancel₀ hne
    linear_combination -ι X * k1 + k2
  refine no_generator (r := r) (w := α + β * ι X) r.2 (hX ▸ t.2)
    ((O.to α.2 (by omega)).add ((O.mul β.2 (O.poly (dl_self X))).to (by simp))) ?_
  have k4 : (h : K) * ι q = α + β * ι X := by
    rw [← k3]; field_simp
  rw [← k4]
  field_simp at k1
  linear_combination -k1

end MB03

theorem salce_zanardo_false :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      (∀ M : Matrix (Fin 2) (Fin 2) R, M.det = 0 →
        ∃ L : List (Matrix (Fin 2) (Fin 2) R), (∀ P ∈ L, IsIdempotentElem P) ∧ L.prod = M) ∧
      ¬ IsBezout R :=
  ⟨MB03.R, inferInstance, inferInstance, MB03.id2, MB03.not_bezout⟩

/-- The theorem proves exactly the proposition fixed in Statement.lean. -/
example : SalceZanardoFalse := salce_zanardo_false

#print axioms salce_zanardo_false
