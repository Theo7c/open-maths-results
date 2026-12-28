import SYMB47.Maps
import SYMB47.Symb
import SYMB47.Arith

/-! Theorem B and its consequences. -/

open MvPolynomial

namespace SYMB47

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {k : Type u} [Field k] {r : ℕ} {K : Type v} [Field K] (ι : Polynomial k →+* K)
  (hι : Function.Injective ι)
include hι

theorem J_pow_le {q e : ℕ} (hc : 0 < e * q) (n : ℕ) :
    J k r q e ^ n ≤ (W1 K r (e * q) n).comap (Phi ι r e) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (J_le ι hι q e hc)) n).trans (W_pow_le n)

/-- Elements of `I^(n)` have weight at least `n` in the coordinates `F, y`. -/
theorem Phi_mem {q e n : ℕ} (hr : 0 < r) (he : 0 < e) (hq : 0 < q) {g s : Sr k r}
    (hs : s ∉ P k r) (h : s * g ∈ J k r q e ^ n) : Phi ι r e g ∈ W1 K r (e * q) n := by
  have h1 := J_pow_le ι hι (Nat.mul_pos he hq) n h
  rw [Ideal.mem_comap, map_mul] at h1
  exact mem_W_of_mul (Phi_const ι hι e hr he hs) h1

/-- The lower bound, for all nonzero polynomials (not only forms). -/
theorem lower {q e : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q) (he : q ≤ e) (n : ℕ) :
    ∀ (m : ℕ) (G : Sr k r), G ≠ 0 → Phi ι r e G ∈ W1 K r (e * q) n → 1 ≤ m →
      (m - 1) * r + 1 ≤ n → q * m ≤ G.totalDegree := by
  have hre : 2 * e ≤ r * e := Nat.mul_le_mul_right _ hr
  induction n with
  | zero => intro m G _ _ _ h; omega
  | succ n ih =>
    intro m G hG hW hm hn
    by_cases h0 : Psi ι r e G = 0
    · obtain ⟨G', rfl⟩ := f_dvd_of_Psi ι hι e (by omega) h0
      have hG' : G' ≠ 0 := right_ne_zero_of_mul hG
      have hf := f_ne_zero (k := k) (r := r) e (by omega)
      have hfd : (f k r e).totalDegree = r * e := by
        have h1 : (f k r e).IsHomogeneous (r * e) := by
          refine IsHomogeneous.add ?_ ?_
          · have := (isHomogeneous_X k (0 : Fin (r + 2))).mul
              ((isHomogeneous_X k (Fin.last (r + 1))).pow (r * e - 1))
            rwa [one_mul, Nat.add_sub_cancel' (by omega)] at this
          · have := IsHomogeneous.prod Finset.univ (fun j => vy k r j ^ e) (fun _ => 1 * e)
              fun j _ => (isHomogeneous_X k _).pow e
            simpa using this
        exact h1.totalDegree hf
      rw [totalDegree_mul_of_isDomain hf hG', hfd]
      rw [map_mul, Phi_f ι hι] at hW
      have hW' := mem_W1_of_X_mul hW
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · obtain rfl : m = 1 := by omega
        omega
      · obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
        have h3 : (l + 2 - 1) * r = l * r + r := by
          rw [show l + 2 - 1 = l + 1 by omega]; ring
        have := ih (l + 1) G' hG' hW' (by omega) (by
          rw [Nat.add_sub_cancel]; omega)
        have h4 : q * (l + 2) = q * (l + 1) + q := by ring
        omega
    · obtain ⟨μ, hμ⟩ := ne_zero_iff.1 h0
      have h1 : n + 1 ≤ wt0 r (e * q) μ := theta_mem hW μ hμ
      obtain ⟨M, hM, hμM⟩ := Psi_support ι e G μ hμ
      have h2 := le_totalDegree hM
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc, Fin.sum_univ_succ,
        Fin.castSucc_zero] at h2
      have h3 := count (fun l : Fin r => M l.succ.castSucc) (j := M 0) (by omega) hq he hm hn
        (by simpa only [wt0, hμM] using h1)
      omega

theorem isGraded_I {q e : ℕ} (hr : 2 ≤ r) (he : 0 < e) (hq : 0 < q) : IsGraded (I k r q e) := by
  have hre : 1 ≤ r * e := Nat.mul_pos (by omega) he
  intro d g hg
  obtain ⟨s, hs, hsg⟩ := mem_I.1 hg
  have h1 : Phi ι r e g ∈ W1 K r (e * q) 1 :=
    Phi_mem ι hι (by omega) he hq hs (by rwa [pow_one])
  obtain ⟨M, hM⟩ := w_pow_mul_mem_J ι hι q e (theta_mem h1)
  refine mem_I.2 ⟨vw k r ^ M, fun h => vw_notMem ((P_isPrime k r).mem_of_pow_mem M h), ?_⟩
  have h2 := isGraded_J hre (1 * M + d) hM
  rwa [DirectSum.coe_decompose_mul_add_of_left_mem _
    ((isHomogeneous_X k (Fin.last (r + 1))).pow M)] at h2

end

section
variable {k : Type u} [Field k] {r : ℕ}

/-- The upper bound: `x^(qm)` lies in `I^(n)` when `n ≤ m r`. -/
theorem upper (p : ℕ) [Fact p.Prime] [CharP k p] {a e n m : ℕ} (hr : 2 ≤ r) (hq : r ≤ p ^ a)
    (he : 0 < e) (hn : n ≤ m * r) :
    vx k r ^ (p ^ a * m) ∈ symbolicPower (I k r (p ^ a) e) n := by
  have hp : 0 < p ^ a := by omega
  rw [mem_symbolicPower (by omega) he hp]
  refine ⟨((vw k r ^ (r * e - 1)) ^ p ^ a) ^ m, ?_, ?_⟩
  · intro h
    have hP := P_isPrime k r
    exact vw_notMem (hP.mem_of_pow_mem _ (hP.mem_of_pow_mem _ (hP.mem_of_pow_mem _ h)))
  · rw [pow_mul, ← mul_pow]
    refine Ideal.pow_le_pow_right hn ?_
    rw [mul_comm m r, pow_mul]
    refine Ideal.pow_mem_pow ?_ m
    have h1 : (vw k r ^ (r * e - 1)) ^ p ^ a * vx k r ^ p ^ a =
        f k r e ^ p ^ a - ∏ j, vy k r j ^ (e * p ^ a) := by
      have h2 : vw k r ^ (r * e - 1) * vx k r = f k r e - ∏ j, vy k r j ^ e := by rw [f]; ring
      rw [← mul_pow, h2, sub_pow_char_pow, ← Finset.prod_pow]
      simp only [pow_mul]
    rw [h1]
    refine Ideal.sub_mem _ ?_ ?_
    · have hf : f k r e ∈ J k r (p ^ a) e := Ideal.subset_span (Or.inl rfl)
      exact Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow hf _)
    · have := Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin r)))
        (I := fun _ => J k r (p ^ a) e) (x := fun j => vy k r j ^ (e * p ^ a))
        fun j _ => Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      simpa using this

end

theorem theoremB : TheoremB.{u} := by
  intro p _ k _ _ r a e hr hq he
  have hp : 0 < p ^ a := by omega
  have he0 : 0 < e := by omega
  have hι : Function.Injective (algebraMap (Polynomial k) (FractionRing (Polynomial k))) :=
    IsFractionRing.injective _ _
  have hre : 2 * e ≤ r * e := Nat.mul_le_mul_right _ hr
  have hprim := isPrimary_I (k := k) (r := r) (e := e) (by omega) he0 hp
  refine ⟨isGraded_I _ hι hr he0 hp, ?_, hprim.ne_top, hprim, radical_I (by omega) he0 hp, ?_⟩
  · intro h
    have h1 : f k r e ∈ I k r (p ^ a) e := J_le_I _ _ (Ideal.subset_span (Or.inl rfl))
    rw [h] at h1
    exact f_ne_zero e (by omega) h1
  · intro n hn
    obtain ⟨m, hm, h1, h2⟩ := exists_ceil (r := r) (by omega) hn
    rw [ceil_eq (by omega) hm h1 h2]
    have hx : ∃ F ∈ symbolicPower (I k r (p ^ a) e) n, F ≠ 0 ∧ F.IsHomogeneous (p ^ a * m) := by
      refine ⟨vx k r ^ (p ^ a * m), upper p hr hq he0 h2, pow_ne_zero _ (X_ne_zero _), ?_⟩
      have := (isHomogeneous_X k (0 : Fin (r + 2))).pow (p ^ a * m)
      rwa [one_mul] at this
    refine le_antisymm (Nat.sInf_le hx) (le_csInf ⟨_, hx⟩ ?_)
    rintro d ⟨F, hF, h0, hd⟩
    obtain ⟨s, hs, hsF⟩ := (mem_symbolicPower (by omega) he0 hp n F).1 hF
    rw [← hd.totalDegree h0]
    exact lower _ hι hr hp he n m F h0 (Phi_mem _ hι (by omega) he0 hp hs hsF) hm h1

theorem noSmallerConstant : NoSmallerConstant.{u} := by
  intro p hp k _ _ N hN
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hq : r ≤ p ^ r := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨hg, h0, h1, -, -, hα⟩ := theoremB p k r r (p ^ r) (by omega) hq le_rfl
  have key : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, (m - 1) * r + 1 ≤ n → n ≤ m * r →
      alpha (symbolicPower (I k r (p ^ r) (p ^ r)) n) = p ^ r * m := by
    intro m hm n h2 h3
    rw [hα n (by omega), ceil_eq (by omega) hm h2 h3]
  have hmr : ∀ m : ℕ, 1 ≤ m → (m - 1) * r + r = m * r := by
    intro m hm
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  refine ⟨I k r (p ^ r) (p ^ r), hg, h0, h1, ?_, ?_⟩
  · intro m hm n h2 h3
    rw [Nat.add_sub_cancel] at *
    have := hmr m hm
    rw [key m hm n h2 h3, key m hm (m * r) (by omega) le_rfl]
  · rintro A hA ⟨n₀, H⟩
    rw [Nat.add_sub_cancel] at hA
    have h2 := hmr (n₀ + 1) (by omega)
    have h3 : n₀ + 1 ≤ (n₀ + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
    have h4 := H ((n₀ + 1) * r) (by omega)
    rw [key (n₀ + 1) (by omega) _ (by omega) (by omega),
      key (n₀ + 1) (by omega) _ (by omega) le_rfl] at h4
    exact lt_irrefl _ h4

theorem question46Fails : Question46Fails.{u} := by
  intro p hp k _ _ N hN h
  obtain ⟨I, hg, h0, h1, -, h2⟩ := noSmallerConstant p k N hN
  exact h2 1 (by omega) ⟨1, fun n hn => h I hg h0 h1 n hn⟩

/-- The hand-checked case `N = 3`, `p = 2`: `α(I) = α(I^(2)) = 2` for `f = x w^3 + y^2 z^2`. -/
theorem case_N3_p2 : alpha (symbolicPower (I (ZMod 2) 2 2 2) 1) = 2 ∧
    alpha (symbolicPower (I (ZMod 2) 2 2 2) 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (theoremB 2 (ZMod 2) 2 1 2 le_rfl le_rfl le_rfl).2.2.2.2.2
  rw [pow_one] at h
  refine ⟨?_, ?_⟩
  · rw [h 1 le_rfl, ceil_eq (m := 1) (by norm_num) le_rfl (by norm_num) (by norm_num)]
  · rw [h 2 (by norm_num), ceil_eq (m := 1) (by norm_num) le_rfl (by norm_num) (by norm_num)]

end SYMB47

#print axioms SYMB47.theoremB
#print axioms SYMB47.noSmallerConstant
#print axioms SYMB47.question46Fails
#print axioms SYMB47.case_N3_p2
