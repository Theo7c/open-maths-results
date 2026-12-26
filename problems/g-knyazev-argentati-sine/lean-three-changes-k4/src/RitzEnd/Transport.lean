import RitzEnd.Statement

/-!
Link 8, for every level `p`: principal bases, the spectrum of the difference of the projections,
the trace step, constant signs, frame swap. The certificate is the hypothesis `PrincipalCertP`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. Certificate for a rank-`p` reflection -/

/-- `I - 2 A A*`. It is a reflection when `A* A = I`. -/
def reflP {k p : ℕ} (A : Mat k p) : Mat k k := 1 - (2 : ℂ) • (A * Aᴴ)

def CertP {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (A : Mat k p) : Prop :=
  ∃ (N : Mat k k) (hN : N.IsHermitian),
    (∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) ∧
    N.trace = (((k : ℝ) - 2 * p : ℝ) : ℂ) ∧
    ∃ hD : (diff X Y (reflP A) N).IsHermitian, Majorized (eigs _ hD) (spectralVector d c)

def PrincipalCertP : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (A : Mat k p),
    1 ≤ p → p + 1 ≤ k → Principal X Y c → Aᴴ * A = 1 → CertP X Y c A

/-- The generic case: `d ≥ 2k`, distinct cosines strictly between `0` and `1`. -/
def GenericCertP : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (A : Mat k p),
    2 * k ≤ d → 1 ≤ p → p + 1 ≤ k → Principal X Y c → StrictMono c →
      (∀ i, 0 < c i ∧ c i < 1) → Aᴴ * A = 1 → CertP X Y c A

theorem reflP_herm {k p : ℕ} (A : Mat k p) : (reflP A).IsHermitian := by
  show (reflP A)ᴴ = reflP A
  simp [reflP, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]

theorem diff_herm {d k : ℕ} (X Y : Mat d k) (M N : Mat k k) (hM : M.IsHermitian)
    (hN : N.IsHermitian) : (diff X Y M N).IsHermitian :=
  (isHermitian_mul_mul_conjTranspose X hM).sub (isHermitian_mul_mul_conjTranspose Y hN)

/-! ## 2. The sines as a sequence -/

/-- `σ_j`, and `0` from `k` on. -/
def sn {k : ℕ} (c : Fin k → ℝ) (j : ℕ) : ℝ := if h : j < k then sig (c ⟨j, h⟩) else 0

/-- Entry `i` of the comparison spectrum in dimension `d`. -/
def vfun {k : ℕ} (d : ℕ) (c : Fin k → ℝ) (i : ℕ) : ℝ := sn c i - sn c (d - 1 - i)

theorem sig_nonneg (c : ℝ) : 0 ≤ sig c := Real.sqrt_nonneg _

theorem sig_sq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : sig c ^ 2 = 1 - c ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem sig_le_one (c : ℝ) : sig c ≤ 1 :=
  Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg c]⟩

theorem sig_pos (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) : 0 < sig c :=
  Real.sqrt_pos.2 (by nlinarith)

theorem sig_one : sig 1 = 0 := by simp [sig]

theorem sn_fin {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : sn c i = sig (c i) := by
  unfold sn
  rw [dif_pos i.2]

theorem sn_nonneg {k : ℕ} (c : Fin k → ℝ) (j : ℕ) : 0 ≤ sn c j := by
  unfold sn
  split_ifs
  · exact sig_nonneg _
  · exact le_rfl

theorem sn_anti {k : ℕ} (c : Fin k → ℝ) (hm : Monotone c) (h0 : ∀ i, 0 ≤ c i) :
    Antitone (sn c) := by
  intro a b hab
  unfold sn
  split_ifs with hb ha ha
  · have h := hm (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ from hab)
    exact Real.sqrt_le_sqrt (by nlinarith [h0 ⟨a, ha⟩])
  · omega
  · exact sig_nonneg _
  · exact le_rfl

theorem vfun_anti {k : ℕ} (d : ℕ) (c : Fin k → ℝ) (hm : Monotone c) (h0 : ∀ i, 0 ≤ c i) :
    Antitone fun i : Fin d => vfun d c i := by
  intro a b hab
  have h : (a : ℕ) ≤ b := hab
  exact sub_le_sub (sn_anti c hm h0 h) (sn_anti c hm h0 (by omega))

/-- The number of nonzero sines. -/
theorem exists_rank {k : ℕ} (c : Fin k → ℝ) (hm : Monotone c) :
    ∃ r ≤ k, ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r := by
  classical
  have hP : ∃ n, ∀ i : Fin k, n ≤ (i : ℕ) → ¬ c i < 1 :=
    ⟨k, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  refine ⟨Nat.find hP, Nat.find_min' hP fun i hi => absurd i.2 (not_lt.2 hi), fun i => ?_⟩
  constructor
  · intro h
    by_contra hn
    exact Nat.find_spec hP i (not_lt.1 hn) h
  · intro h
    by_contra hn
    have h2 : Nat.find hP ≤ (i : ℕ) := Nat.find_min' hP fun j hj hj1 =>
      hn (lt_of_le_of_lt (hm (show i ≤ j from hj)) hj1)
    omega

theorem sn_zero {k r : ℕ} (c : Fin k → ℝ) (h1 : ∀ i, c i ≤ 1)
    (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) (j : ℕ) (hj : r ≤ j) : sn c j = 0 := by
  unfold sn
  split_ifs with h
  · have h2 : ¬ c ⟨j, h⟩ < 1 := by
      rw [hr]
      exact not_lt.2 hj
    rw [le_antisymm (h1 _) (not_lt.1 h2), sig_one]
  · rfl

theorem spectralVector_eq {d k r : ℕ} (c : Fin k → ℝ) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1)
    (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) (hrk : r ≤ k) (h2r : 2 * r ≤ d) :
    spectralVector d c = List.ofFn fun i : Fin d => vfun d c i := by
  have hz := sn_zero c h1 hr
  have hsplit : (List.ofFn fun i => sig (c i)) =
      (List.ofFn fun i : Fin r => sn c i) ++ List.replicate (k - r) 0 := by
    refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
    have hik : i < k := by simpa using hi
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with h
    · rw [List.getElem_ofFn]
      exact (sn_fin c ⟨i, hik⟩).symm
    · have h3 : r ≤ i := by simpa using h
      rw [List.getElem_replicate]
      exact (sn_fin c ⟨i, hik⟩).symm.trans (hz i h3)
  have hfil : (List.ofFn fun i => sig (c i)).filter (fun x => decide (0 < x)) =
      List.ofFn fun i : Fin r => sn c i := by
    have ha : (List.ofFn fun i : Fin r => sn c i).filter (fun x => decide (0 < x)) =
        List.ofFn fun i : Fin r => sn c i := by
      refine List.filter_eq_self.2 fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      have hik : (i : ℕ) < k := lt_of_lt_of_le i.2 hrk
      have h3 : sn c i = sig (c ⟨i, hik⟩) := sn_fin c ⟨i, hik⟩
      rw [decide_eq_true_eq, h3]
      exact sig_pos _ (h0 _) ((hr _).2 i.2)
    have hb : (List.replicate (k - r) (0 : ℝ)).filter (fun x => decide (0 < x)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rw [List.eq_of_mem_replicate hx]
      simp
    rw [hsplit, List.filter_append, ha, hb, List.append_nil]
  unfold spectralVector signedSpectrum
  simp only [hfil, List.length_ofFn]
  refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
  have hid : i < d := by simpa using hi'
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with hA
  · rw [List.getElem_append]
    split_ifs with hB
    · have hir : i < r := by simpa using hB
      rw [List.getElem_ofFn]
      show sn c i = sn c i - sn c (d - 1 - i)
      rw [hz (d - 1 - i) (by omega), sub_zero]
    · have h3 : r ≤ i := by simpa using hB
      have h4 : i < r + (d - 2 * r) := by simpa using hA
      rw [List.getElem_replicate]
      show (0 : ℝ) = sn c i - sn c (d - 1 - i)
      rw [hz i h3, hz (d - 1 - i) (by omega), sub_zero]
  · have h3 : r + (d - 2 * r) ≤ i := by simpa using hA
    rw [List.getElem_map, List.getElem_reverse, List.getElem_ofFn]
    show _ = sn c i - sn c (d - 1 - i)
    rw [hz i (by omega), zero_sub]
    refine congrArg (fun n => -sn c n) ?_
    simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega

theorem sum_vfun {k : ℕ} (d : ℕ) (c : Fin k → ℝ) : ∑ i ∈ Finset.range d, vfun d c i = 0 := by
  unfold vfun
  rw [Finset.sum_sub_distrib, Finset.sum_range_reflect (sn c) d, sub_self]

theorem vfun_reflect {k d i : ℕ} (c : Fin k → ℝ) (hi : i < d) :
    vfun d c (d - 1 - i) = -vfun d c i := by
  unfold vfun
  rw [show d - 1 - (d - 1 - i) = i by omega, neg_sub]

/-! ## 3. Principal bases and the planes -/

theorem one_sub_lkD {k : ℕ} (a : Fin k → ℝ) : (1 : Mat k k) - lkD a = lkD fun i => 1 - a i := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.sub_apply, Matrix.one_apply_eq, lkD_app, lkD_app, Complex.ofReal_sub,
      Complex.ofReal_one]
  · rw [Matrix.sub_apply, Matrix.one_apply_ne h, lkD_ne _ h, lkD_ne _ h, sub_zero]

/-- `Y = X C + U₀ S` with `U₀` orthonormal on the nonzero sines and orthogonal to `X`. -/
theorem frame_split {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c) :
    ∃ U0 : Mat d k, Xᴴ * U0 = 0 ∧ (U0ᴴ * U0 = lkD fun i => if c i < 1 then 1 else 0) ∧
      Y = X * lkD c + U0 * lkD fun i => sig (c i) := by
  obtain ⟨hX, hY, hXY, -, h0, h1⟩ := hP
  have hX' : Xᴴ * X = 1 := hX
  have hY' : Yᴴ * Y = 1 := hY
  have hXY' : Xᴴ * Y = lkD c := hXY
  have hYX := lk_cos_symm X Y c hXY'
  obtain ⟨E, hE⟩ : ∃ E : Mat d k, E = Y - X * lkD c := ⟨_, rfl⟩
  have hXE : Xᴴ * E = 0 := by
    rw [hE, Matrix.mul_sub, hXY', ← Matrix.mul_assoc, hX', Matrix.one_mul, sub_self]
  have hEE : Eᴴ * E = lkD fun i => 1 - c i * c i := by
    have h2 : Eᴴ = Yᴴ - lkD c * Xᴴ := by
      rw [hE, conjTranspose_sub, conjTranspose_mul, lkD_star]
    rw [h2, Matrix.sub_mul, Matrix.mul_assoc (lkD c), hXE, Matrix.mul_zero, sub_zero, hE,
      Matrix.mul_sub, hY', ← Matrix.mul_assoc, hYX, lkD_mul, one_sub_lkD]
  refine ⟨E * lkD fun i => (sig (c i))⁻¹, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hXE, Matrix.zero_mul]
  · have h2 : (E * lkD fun i => (sig (c i))⁻¹)ᴴ * (E * lkD fun i => (sig (c i))⁻¹) =
        (lkD fun i => (sig (c i))⁻¹) * (Eᴴ * E) * lkD fun i => (sig (c i))⁻¹ := by
      rw [conjTranspose_mul, lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h2, hEE, lkD_mul, lkD_mul]
    refine congrArg lkD (funext fun i => ?_)
    split_ifs with h
    · have hs := sig_pos _ (h0 i) h
      have h3 : 1 - c i * c i = sig (c i) * sig (c i) := by
        nlinarith [sig_sq _ (h0 i) (h1 i)]
      rw [h3]
      field_simp
    · rw [le_antisymm (h1 i) (not_lt.1 h), sig_one]
      simp
  · have hfix : (E * lkD fun i => (sig (c i))⁻¹ * sig (c i)) = E := by
      ext a i
      rw [mul_diagonal]
      dsimp only
      by_cases h : c i < 1
      · rw [inv_mul_cancel₀ (sig_pos _ (h0 i) h).ne', Complex.ofReal_one, mul_one]
      · have hc : c i = 1 := le_antisymm (h1 i) (not_lt.1 h)
        have hcol : lkN (fun s => E s i) ≤ 0 := by
          rw [lk_col, hEE, lkD_app, Complex.ofReal_re, hc]
          norm_num
        have h3 : E a i = 0 := congrFun (lkN_eq_zero _ hcol) a
        rw [h3, zero_mul]
    rw [Matrix.mul_assoc, lkD_mul, hfix, hE]
    exact (add_sub_cancel _ _).symm

theorem comb_gram {d k : ℕ} (X U : Mat d k) (e : Fin k → ℝ) (hX : Xᴴ * X = 1) (hXU : Xᴴ * U = 0)
    (hU : Uᴴ * U = lkD e) (a b a' b' : Fin k → ℝ) :
    (X * lkD a + U * lkD b)ᴴ * (X * lkD a' + U * lkD b') =
      lkD fun i => a i * a' i + b i * e i * b' i := by
  have hUX : Uᴴ * X = 0 := by
    have h := congrArg conjTranspose hXU
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have key : ∀ (P Q : Mat d k) (u v : Fin k → ℝ),
      (P * lkD u)ᴴ * (Q * lkD v) = lkD u * (Pᴴ * Q) * lkD v := by
    intro P Q u v
    rw [conjTranspose_mul, lkD_star]
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, key, key, key, key,
    hX, hXU, hUX, hU]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, lkD_mul]
  rw [diagonal_add]
  exact congrArg diagonal (funext fun i => by push_cast; ring)

/-- The eigenvectors of `X X* - Y Y*` in the principal planes. -/
theorem planes {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c) :
    ∃ P Q : Mat d k, (∀ i j, c i < 1 → c j < 1 → (Pᴴ * P) i j = (1 : Mat k k) i j ∧
        (Qᴴ * Q) i j = (1 : Mat k k) i j ∧ (Pᴴ * Q) i j = 0) ∧
      X * Xᴴ - Y * Yᴴ =
        P * (lkD fun i => sig (c i)) * Pᴴ - Q * (lkD fun i => sig (c i)) * Qᴴ := by
  obtain ⟨U, hXU, hUU, hYeq⟩ := frame_split X Y c hP
  obtain ⟨hX, -, -, -, h0, h1⟩ := hP
  have hX' : Xᴴ * X = 1 := hX
  obtain ⟨α, hα⟩ : ∃ α : Fin k → ℝ, ∀ i, α i = Real.sqrt ((1 + sig (c i)) / 2) :=
    ⟨_, fun i => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin k → ℝ, ∀ i, β i = Real.sqrt ((1 - sig (c i)) / 2) :=
    ⟨_, fun i => rfl⟩
  have hα2 : ∀ i, α i ^ 2 = (1 + sig (c i)) / 2 := fun i => by
    rw [hα i, Real.sq_sqrt (by linarith [sig_nonneg (c i)])]
  have hβ2 : ∀ i, β i ^ 2 = (1 - sig (c i)) / 2 := fun i => by
    rw [hβ i, Real.sq_sqrt (by linarith [sig_le_one (c i)])]
  have hs2 : ∀ i, sig (c i) ^ 2 = 1 - c i ^ 2 := fun i => sig_sq _ (h0 i) (h1 i)
  have hαβ : ∀ i, α i * β i = c i / 2 := by
    intro i
    have h : (α i * β i) ^ 2 = (c i / 2) ^ 2 := by
      rw [mul_pow, hα2, hβ2]
      nlinarith [hs2 i]
    refine (sq_eq_sq₀ (mul_nonneg ?_ ?_) (by linarith [h0 i])).1 h
    · rw [hα i]
      exact Real.sqrt_nonneg _
    · rw [hβ i]
      exact Real.sqrt_nonneg _
  obtain ⟨P, hPd⟩ : ∃ P : Mat d k, P = X * lkD α + U * lkD (fun i => -β i) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : Mat d k, Q = X * lkD β + U * lkD α := ⟨_, rfl⟩
  refine ⟨P, Q, fun i j hi hj => ?_, ?_⟩
  · have hPP : Pᴴ * P = lkD fun i => α i * α i + -β i * (if c i < 1 then 1 else 0) * -β i := by
      rw [hPd]
      exact comb_gram X U _ hX' hXU hUU _ _ _ _
    have hQQ : Qᴴ * Q = lkD fun i => β i * β i + α i * (if c i < 1 then 1 else 0) * α i := by
      rw [hQd]
      exact comb_gram X U _ hX' hXU hUU _ _ _ _
    have hPQ : Pᴴ * Q = lkD fun i => α i * β i + -β i * (if c i < 1 then 1 else 0) * α i := by
      rw [hPd, hQd]
      exact comb_gram X U _ hX' hXU hUU _ _ _ _
    rw [hPP, hQQ, hPQ]
    by_cases hij : i = j
    · subst hij
      simp only [lkD_app, Matrix.one_apply_eq, if_pos hi]
      refine ⟨?_, ?_, ?_⟩
      · rw [show α i * α i + -β i * 1 * -β i = 1 by nlinarith [hα2 i, hβ2 i], Complex.ofReal_one]
      · rw [show β i * β i + α i * 1 * α i = 1 by nlinarith [hα2 i, hβ2 i], Complex.ofReal_one]
      · rw [show α i * β i + -β i * 1 * α i = 0 by ring, Complex.ofReal_zero]
    · simp only [lkD_ne _ hij, Matrix.one_apply_ne hij, and_self]
  · have hYe : ∀ a i, Y a i = X a i * (c i : ℂ) + U a i * (sig (c i) : ℂ) := by
      intro a i
      conv_lhs => rw [hYeq]
      rw [Matrix.add_apply, mul_diagonal, mul_diagonal]
    have hPe : ∀ a i, P a i = X a i * (α i : ℂ) + U a i * ((-β i : ℝ) : ℂ) := by
      intro a i
      rw [hPd, Matrix.add_apply, mul_diagonal, mul_diagonal]
    have hQe : ∀ a i, Q a i = X a i * (β i : ℂ) + U a i * (α i : ℂ) := by
      intro a i
      rw [hQd, Matrix.add_apply, mul_diagonal, mul_diagonal]
    ext a b
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (α i : ℂ) ^ 2 - (β i : ℂ) ^ 2 = (sig (c i) : ℂ) := by
      have h : α i ^ 2 - β i ^ 2 = sig (c i) := by rw [hα2, hβ2]; ring
      exact_mod_cast h
    have e2 : 2 * (α i : ℂ) * (β i : ℂ) = (c i : ℂ) := by
      have h : 2 * α i * β i = c i := by rw [mul_assoc, hαβ]; ring
      exact_mod_cast h
    have e3 : (sig (c i) : ℂ) ^ 2 = 1 - (c i : ℂ) ^ 2 := by exact_mod_cast hs2 i
    simp only [conjTranspose_apply, mul_diagonal, hYe, hPe, hQe, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
    linear_combination (-(X a i * (starRingEnd ℂ) (X b i))) * e3 +
      ((sig (c i) : ℂ) * (U a i * (starRingEnd ℂ) (U b i) -
        X a i * (starRingEnd ℂ) (X b i))) * e1 +
      ((sig (c i) : ℂ) * (X a i * (starRingEnd ℂ) (U b i) +
        U a i * (starRingEnd ℂ) (X b i))) * e2

/-- Vectors orthonormal on `s` are part of an orthonormal basis, at the places `f`. -/
theorem extend_family {ι : Type*} {d : ℕ} (f : ι → Fin d) (hf : Function.Injective f)
    (v : ι → EuclideanSpace ℂ (Fin d)) (s : Set ι) (hv : Orthonormal ℂ (s.domRestrict v)) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), ∀ i ∈ s, b (f i) = v i := by
  classical
  have hV : Orthonormal ℂ ((f '' s).domRestrict (Function.extend f v 0)) := by
    refine orthonormal_iff_ite.2 ?_
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
    have h := orthonormal_iff_ite.1 hv ⟨i, hi⟩ ⟨j, hj⟩
    show inner ℂ (Function.extend f v 0 (f i)) (Function.extend f v 0 (f j)) = _
    rw [hf.extend_apply, hf.extend_apply]
    refine h.trans ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg fun e => hij (congrArg Subtype.val e),
        if_neg fun e => hij (hf (congrArg Subtype.val e))]
  obtain ⟨b, hb⟩ := hV.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  refine ⟨b, fun i hi => ?_⟩
  rw [hb (f i) ⟨i, hi, rfl⟩, hf.extend_apply]

/-- `2r ≤ d`, and the diagonal form of `X X* - Y Y*`. -/
theorem proj_diag {d k r : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (hrk : r ≤ k) (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) :
    2 * r ≤ d ∧ ∃ W : Mat d d, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      X * Xᴴ - Y * Yᴴ = W * (lkD fun i : Fin d => vfun d c i) * Wᴴ := by
  obtain ⟨P, Q, hG, hD⟩ := planes X Y c hP
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  have hz := sn_zero c h1 hr
  obtain ⟨ι, hι⟩ : ∃ ι : Fin r → Fin k, ι = Fin.castLE hrk := ⟨_, rfl⟩
  have hιv : ∀ j, (ι j : ℕ) = j := fun j => by rw [hι]; rfl
  have hinj : Function.Injective ι := by
    rw [hι]
    exact Fin.castLE_injective hrk
  have hc : ∀ j, c (ι j) < 1 := fun j => (hr _).2 (by rw [hιv]; exact j.2)
  obtain ⟨g, hg⟩ : ∃ g : Fin r ⊕ Fin r → EuclideanSpace ℂ (Fin d),
      g = Sum.elim (fun j => lkVec P (ι j)) (fun j => lkVec Q (ι j)) := ⟨_, rfl⟩
  have hone : ∀ a b : Fin r, (1 : Mat k k) (ι a) (ι b) = if a = b then 1 else 0 := by
    intro a b
    rw [Matrix.one_apply]
    simp only [hinj.eq_iff]
  have horth : Orthonormal ℂ g := by
    refine orthonormal_iff_ite.2 ?_
    rintro (a | a) (b | b)
    · rw [hg]
      simp only [Sum.elim_inl, Sum.inl.injEq]
      rw [lk_inner_vec, (hG _ _ (hc a) (hc b)).1, hone]
    · rw [hg]
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [lk_inner_vec, (hG _ _ (hc a) (hc b)).2.2]
    · rw [hg]
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      have h : Qᴴ * P = (Pᴴ * Q)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [lk_inner_vec, h, conjTranspose_apply, (hG _ _ (hc b) (hc a)).2.2, star_zero]
    · rw [hg]
      simp only [Sum.elim_inr, Sum.inr.injEq]
      rw [lk_inner_vec, (hG _ _ (hc a) (hc b)).2.1, hone]
  have h2r : 2 * r ≤ d := by
    have h := horth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_fin, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨F, hF1, hF2⟩ : ∃ F : Fin r ⊕ Fin r → Fin d,
      (∀ j : Fin r, (F (Sum.inl j) : ℕ) = j) ∧
      (∀ j : Fin r, (F (Sum.inr j) : ℕ) = d - 1 - j) :=
    ⟨Sum.elim (fun j => ⟨j, by omega⟩) (fun j => ⟨d - 1 - j, by omega⟩), fun j => rfl,
      fun j => rfl⟩
  have hFinj : Function.Injective F := by
    rintro (a | a) (b | b) h
    all_goals have h' := congrArg Fin.val h
    all_goals simp only [hF1, hF2] at h'
    · exact congrArg Sum.inl (Fin.ext h')
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨b, hb⟩ := extend_family F hFinj g Set.univ (horth.comp _ Subtype.val_injective)
  have hW1 : (lkMat b)ᴴ * lkMat b = 1 := (lk_orth (lkMat b)).1 b.orthonormal
  refine ⟨h2r, lkMat b, hW1, mul_eq_one_comm.1 hW1, ?_⟩
  rw [hD]
  ext x y
  have hentry : ∀ (W : Mat d d) (v : Fin d → ℝ),
      (W * lkD v * Wᴴ) x y = ∑ i, W x i * (v i : ℂ) * star (W y i) := by
    intro W v
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
  have hentry' : ∀ (R : Mat d k), (R * (lkD fun i => sig (c i)) * Rᴴ) x y =
      ∑ j : Fin r, R x (ι j) * (sig (c (ι j)) : ℂ) * star (R y (ι j)) := by
    intro R
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective ι hinj _ _ (fun i hi => ?_) (fun j => ?_)).symm
    · have h : r ≤ (i : ℕ) := by
        by_contra hn
        exact hi ⟨⟨i, not_le.1 hn⟩, Fin.ext (by rw [hιv])⟩
      have h0 : sig (c i) = 0 := (sn_fin c i).symm.trans (hz _ h)
      rw [mul_diagonal]
      dsimp only
      rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
    · rw [mul_diagonal, conjTranspose_apply]
  have hW : (lkMat b * (lkD fun i : Fin d => vfun d c i) * (lkMat b)ᴴ) x y =
      ∑ a : Fin r ⊕ Fin r, lkMat b x (F a) * (vfun d c (F a) : ℂ) * star (lkMat b y (F a)) := by
    rw [hentry]
    refine (Fintype.sum_of_injective F hFinj _ _ (fun i hi => ?_) (fun a => rfl)).symm
    have h3 : r ≤ (i : ℕ) := by
      by_contra hn
      exact hi ⟨Sum.inl ⟨i, not_le.1 hn⟩, Fin.ext (by rw [hF1])⟩
    have h4 : r ≤ d - 1 - (i : ℕ) := by
      by_contra hn
      have hid := i.2
      exact hi ⟨Sum.inr ⟨d - 1 - i, not_le.1 hn⟩, Fin.ext (by rw [hF2]; show d - 1 - (d - 1 - (i : ℕ)) = i; omega)⟩
    have h0 : vfun d c i = 0 := by
      unfold vfun
      rw [hz _ h3, hz _ h4, sub_zero]
    rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
  have hcol : ∀ a, lkMat b x (F a) = (g a).ofLp x ∧ lkMat b y (F a) = (g a).ofLp y := by
    intro a
    have h := hb a (Set.mem_univ a)
    exact ⟨congrArg (fun w : EuclideanSpace ℂ (Fin d) => w.ofLp x) h,
      congrArg (fun w : EuclideanSpace ℂ (Fin d) => w.ofLp y) h⟩
  have hsig : ∀ j : Fin r, sn c j = sig (c (ι j)) := fun j => by
    rw [← sn_fin, hιv]
  have vP : ∀ j : Fin r, vfun d c (F (Sum.inl j)) = sig (c (ι j)) := by
    intro j
    have := j.2
    unfold vfun
    rw [hF1, hz (d - 1 - j) (by omega), sub_zero, hsig]
  have vQ : ∀ j : Fin r, vfun d c (F (Sum.inr j)) = -sig (c (ι j)) := by
    intro j
    have := j.2
    unfold vfun
    rw [hF2, show d - 1 - (d - 1 - (j : ℕ)) = j by omega, hz (d - 1 - j) (by omega), zero_sub,
      hsig]
  rw [Matrix.sub_apply, hentry', hentry', hW, Fintype.sum_sum_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · rw [(hcol _).1, (hcol _).2, vP, hg]
    rfl
  · rw [(hcol _).1, (hcol _).2, vQ, hg, Complex.ofReal_neg, mul_neg, neg_mul]
    rfl

theorem principalChange_proved : PrincipalChange := by
  intro d k X Y hX hY
  have hX' : Xᴴ * X = 1 := hX
  have hY' : Yᴴ * Y = 1 := hY
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hc, hc0, hd⟩ := lk_svd (Xᴴ * Y)
  have hiso : ∀ (Z : Mat d k) (W : Mat k k), Zᴴ * Z = 1 → Wᴴ * W = 1 →
      (Z * W)ᴴ * (Z * W) = 1 := by
    intro Z W hZ hW
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul, hW]
  have hXY : (X * U)ᴴ * (Y * V) = lkD c := by
    rw [← hd, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact ⟨U, V, c, hU1, hU2, hV1, hV2, hiso X U hX' hU1, hiso Y V hY' hV1, hXY, hc, hc0,
    lk_cos_le _ _ c (hiso X U hX' hU1) (hiso Y V hY' hV1) hXY⟩

theorem projectionSpectrum_proved : ProjectionSpectrum := by
  intro d k X Y c hD hP
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, W, -, hW2, hW⟩ := proj_diag X Y c hP hrk hr
  rw [spectralVector_eq c h0 h1 hr hrk h2r]
  refine List.ext_getElem (by rw [eigs_length, List.length_ofFn]) fun i hi hi' => ?_
  have hid : i < d := by simpa using hi'
  have h := lk_eigs_of_diag _ W hD (fun j : Fin d => vfun d c j) (vfun_anti d c hm h0) hW2 hW
    ⟨i, hid⟩
  rw [List.getD_eq_getElem _ _ hi] at h
  rw [List.getElem_ofFn]
  exact h

/-! ## 4. Majorisation and the trace bound -/

theorem take_sum_getD (l : List ℝ) : ∀ j, (l.take j).sum = ∑ i ∈ Finset.range j, l.getD i 0 := by
  induction l with
  | nil => intro j; simp
  | cons a l ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']
      simp [add_comm]

/-- Majorisation by the comparison spectrum, written with indexed sums. -/
theorem majorized_iff {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (D : Mat d d) (hD : D.IsHermitian) :
    Majorized (eigs D hD) (spectralVector d c) ↔
      (∀ j ≤ d, ∑ i ∈ Finset.range j, (eigs D hD).getD i 0 ≤
          ∑ i ∈ Finset.range j, vfun d c i) ∧
        ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 = 0 := by
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, -⟩ := proj_diag X Y c hP hrk hr
  have hv := spectralVector_eq (d := d) c h0 h1 hr hrk h2r
  have hlen : (spectralVector d c).length = d := by rw [hv, List.length_ofFn]
  have hlen' : (eigs D hD).length = d := eigs_length _ _
  have htake : ∀ j ≤ d, ((spectralVector d c).take j).sum =
      ∑ i ∈ Finset.range j, vfun d c i := by
    intro j hj
    rw [take_sum_getD]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hid)]
    simp only [hv, List.getElem_ofFn]
  have hsumE : (eigs D hD).sum = ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 := by
    rw [← take_sum_getD, List.take_of_length_le hlen'.le]
  have hsumV : (spectralVector d c).sum = 0 := by
    have h := htake d le_rfl
    rwa [List.take_of_length_le hlen.le, sum_vfun] at h
  unfold Majorized
  rw [hlen, hlen', hsumE, hsumV]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun j hj => ?_, h2⟩
    have h := h3 j hj
    rwa [take_sum_getD, htake j hj] at h
  · rintro ⟨h3, h2⟩
    refine ⟨rfl, h2, fun j hj => ?_⟩
    rw [take_sum_getD, htake j hj]
    exact h3 j hj

/-- The right side, with the sines read from the cosines. -/
def Rc {d k : ℕ} (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, spread A hA (j + 1) * sn c j

theorem dot_vfun {d k r : ℕ} (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ)
    (h1 : ∀ i, c i ≤ 1) (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) (hrk : r ≤ k)
    (h2r : 2 * r ≤ d) :
    ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * vfun d c i = Rc A hA c := by
  have hz := sn_zero c h1 hr
  have hrefl : ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * sn c (d - 1 - i) =
      ∑ i ∈ Finset.range d, (eigs A hA).getD (d - 1 - i) 0 * sn c i := by
    rw [← Finset.sum_range_reflect (fun i => (eigs A hA).getD (d - 1 - i) 0 * sn c i) d]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show d - 1 - (d - 1 - i) = i by omega]
  have hL : ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * vfun d c i =
      ∑ i ∈ Finset.range r, ((eigs A hA).getD i 0 - (eigs A hA).getD (d - 1 - i) 0) * sn c i := by
    simp only [vfun, mul_sub]
    rw [Finset.sum_sub_distrib, hrefl, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [hz i (by simpa using hi), mul_zero]
  have hR : Rc A hA c = ∑ j ∈ Finset.range r, spread A hA (j + 1) * sn c j := by
    symm
    refine Finset.sum_subset (Finset.range_mono hrk) fun i _ hi => ?_
    rw [hz i (by simpa using hi), mul_zero]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  unfold spread
  rw [if_pos (⟨by omega, by omega⟩ : 1 ≤ j + 1 ∧ 2 * (j + 1) ≤ d), Nat.add_sub_cancel,
    show d - (j + 1) = d - 1 - j by omega]

theorem trace_le_Rc {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (A D : Mat d d) (hA : A.IsHermitian) (hD : D.IsHermitian) (hd : 0 < d)
    (hmaj : Majorized (eigs D hD) (spectralVector d c)) : (A * D).trace.re ≤ Rc A hA c := by
  obtain ⟨hle, htot⟩ := (majorized_iff X Y c hP D hD).1 hmaj
  have hm : Monotone c := hP.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, -⟩ := proj_diag X Y c hP hrk hr
  refine (sp_trace_le_eigs A D hA hD).trans ?_
  rw [← dot_vfun A hA c h1 hr hrk h2r]
  have hd' : d - 1 + 1 = d := by omega
  have h := abel_majorisation (fun i => (eigs A hA).getD i 0) (fun i => (eigs D hD).getD i 0)
    (fun i => vfun d c i) (d - 1)
    (fun i hi => sp_getD_antitone A hA i (i + 1) (by omega) (by omega))
    (fun p hp => hle p (by omega)) (by rw [hd', htot, sum_vfun])
  rwa [hd'] at h

/-! ## 5. The levels `1 ≤ p ≤ k - 1` -/

theorem tr_conj {k : ℕ} (U : Mat k k) (hU : Uᴴ * U = 1) (a : Fin k → ℝ) :
    (U * lkD a * Uᴴ).trace.re = ∑ i, a i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, lk_tr_D]

/-- A contraction of trace `k - 2p` cannot beat the signs `+…+ -…-` against `K`. -/
theorem contraction_trace_le {k p : ℕ} (K N : Mat k k) (hK : K.IsHermitian) (hN : N.IsHermitian)
    (hc : ∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) (h1p : 1 ≤ p) (hpk : p + 1 ≤ k)
    (htr : N.trace = (((k : ℝ) - 2 * p : ℝ) : ℂ)) :
    (K * N).trace.re ≤
      ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) * (eigs K hK).getD i 0 := by
  have h1 := sp_trace_le_eigs K N hK hN
  have h2 : ∑ i ∈ Finset.range k, (eigs N hN).getD i 0 = (k : ℝ) - 2 * p := by
    rw [← sp_trace_eq_eigs N hN, htr, Complex.ofReal_re]
  have h3 : ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) = (k : ℝ) - 2 * p := by
    have hsplit : ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) =
        ∑ i ∈ Finset.range (k - p + p), (if i < k - p then (1 : ℝ) else -1) := by
      rw [show k - p + p = k by omega]
    have hfirst : ∑ i ∈ Finset.range (k - p), (if i < k - p then (1 : ℝ) else -1) =
        ((k - p : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)]
      simp
    have hlast : ∑ i ∈ Finset.range p, (if k - p + i < k - p then (1 : ℝ) else -1) =
        -(p : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ => if_neg (by omega : ¬ k - p + i < k - p)]
      simp
    rw [hsplit, Finset.sum_range_add, hfirst, hlast, Nat.cast_sub (by omega : p ≤ k)]
    ring
  obtain ⟨t, ht⟩ : ∃ t, t = (eigs K hK).getD (k - p) 0 := ⟨_, rfl⟩
  have h4 : 0 ≤ ∑ i ∈ Finset.range k, ((eigs K hK).getD i 0 - t) *
      ((if i < k - p then (1 : ℝ) else -1) - (eigs N hN).getD i 0) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hik := Finset.mem_range.1 hi
    have hn := abs_le.1 (hc ⟨i, hik⟩)
    split_ifs with h
    · refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 hn.2)
      rw [ht]
      exact sp_getD_antitone K hK i (k - p) h.le (by omega)
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ?_) (by linarith [hn.1])
      rw [ht]
      exact sp_getD_antitone K hK (k - p) i (not_lt.1 h) hik
  have h5 : ∑ i ∈ Finset.range k, ((eigs K hK).getD i 0 - t) *
      ((if i < k - p then (1 : ℝ) else -1) - (eigs N hN).getD i 0) =
      ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) * (eigs K hK).getD i 0 -
        ∑ i ∈ Finset.range k, (eigs K hK).getD i 0 * (eigs N hN).getD i 0 -
        t * (∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) -
          ∑ i ∈ Finset.range k, (eigs N hN).getD i 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h5, h2, h3, sub_self, mul_zero, sub_zero] at h4
  linarith

theorem level_le (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (h1p : 1 ≤ p)
    (hpk : p + 1 ≤ k) : phi (change hX hY) p ≤ Rc A hA c := by
  obtain ⟨U, h, -, hg, hU1, hU2, hdH⟩ := sp_diag (Xᴴ * A * X) hX
  obtain ⟨e, he⟩ : ∃ e : Fin p → Fin k, ∀ j, (e j : ℕ) = k - p + j :=
    ⟨fun j => ⟨k - p + j, by omega⟩, fun j => rfl⟩
  have hinj : Function.Injective e := by
    intro a b hab
    have h' := congrArg Fin.val hab
    rw [he, he] at h'
    exact Fin.ext (by omega)
  obtain ⟨Ap, hAp⟩ : ∃ Ap : Mat k p, Ap = U.submatrix id e := ⟨_, rfl⟩
  have hApA : Apᴴ * Ap = 1 := by
    rw [hAp]
    exact lk_isom_sub U hU1 e hinj
  obtain ⟨m, hm⟩ : ∃ m : Fin k → ℝ, ∀ i, m i = if (i : ℕ) < k - p then 1 else -1 :=
    ⟨_, fun i => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin k → ℝ, ∀ i, q i = if (i : ℕ) < k - p then 0 else 1 :=
    ⟨_, fun i => rfl⟩
  have hproj : Ap * Apᴴ = U * lkD q * Uᴴ := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective e hinj _ _ (fun i hi => ?_) (fun j => ?_)
    · have hik : (i : ℕ) < k - p := by
        by_contra hn
        have hi2 := i.2
        refine hi ⟨⟨i - (k - p), by omega⟩, Fin.ext ?_⟩
        rw [he]
        show k - p + ((i : ℕ) - (k - p)) = i
        omega
      rw [mul_diagonal, hq, if_pos hik, Complex.ofReal_zero, mul_zero, zero_mul]
    · have h' : q (e j) = 1 := by
        rw [hq, if_neg]
        rw [he]
        omega
      rw [mul_diagonal, h', Complex.ofReal_one, mul_one, hAp]
      rfl
  have hmq : (1 : Mat k k) - (2 : ℂ) • lkD q = lkD m := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, lkD_app, lkD_app, hm, hq,
        smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, lkD_ne _ hab,
        lkD_ne _ hab, smul_zero, sub_zero]
  have hM : reflP Ap = U * lkD m * Uᴴ := by
    unfold reflP
    rw [hproj, ← hmq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, Matrix.mul_smul,
      Matrix.smul_mul]
  obtain ⟨N, hN, hNc, hNt, hD, hmaj⟩ := hCert X Y c Ap h1p hpk hP hApA
  have hd : 0 < d := by
    have := sp_isometry_le X hP.1
    omega
  have hbound := trace_le_Rc X Y c hP A _ hA hD hd hmaj
  have htr : (A * diff X Y (reflP Ap) N).trace =
      (reflP Ap * (Xᴴ * A * X)).trace - (N * (Yᴴ * A * Y)).trace := by
    unfold diff
    rw [Matrix.mul_sub, trace_sub, lk_tr_move, lk_tr_move]
  have hMH : (reflP Ap * (Xᴴ * A * X)).trace.re = ∑ i, m i * h i := by
    have h' : reflP Ap * (Xᴴ * A * X) = U * lkD (fun i => m i * h i) * Uᴴ := by
      have h2 : (U * lkD m * Uᴴ) * (U * lkD h * Uᴴ) = U * (lkD m * (Uᴴ * U) * lkD h) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [hM, hdH, h2, hU1, Matrix.mul_one, lkD_mul]
    rw [h', tr_conj U hU1]
  have hNK : (N * (Yᴴ * A * Y)).trace.re ≤
      ∑ i : Fin k, m i * (eigs _ hY).getD i.val 0 := by
    have h' := contraction_trace_le (Yᴴ * A * Y) N hY hN hNc h1p hpk hNt
    rw [Matrix.trace_mul_comm] at h'
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if i < k - p then (1 : ℝ) else -1) *
      (eigs _ hY).getD i 0) k] at h'
    simpa only [hm] using h'
  have hphi : phi (change hX hY) p =
      ∑ i, m i * h i - ∑ i : Fin k, m i * (eigs _ hY).getD i.val 0 := by
    unfold phi
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Endpoint.change hX hY i = h i - (eigs _ hY).getD i.val 0 := by
      unfold Endpoint.change
      rw [hg i]
    rw [hc, hm]
    split_ifs <;> ring
  rw [htr, Complex.sub_re, hMH] at hbound
  rw [hphi]
  linarith

theorem Principal.symm {d k : ℕ} {X Y : Mat d k} {c : Fin k → ℝ} (h : Principal X Y c) :
    Principal Y X c :=
  ⟨h.2.1, h.1, lk_cos_symm X Y c h.2.2.1, h.2.2.2⟩

theorem change_swap {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (i : Fin k) : change hY hX i = -change hX hY i := by
  unfold Endpoint.change
  rw [neg_sub]

theorem phi_swap {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (p : ℕ) :
    phi (change hY hX) p = -phi (change hX hY) p := by
  unfold phi
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [change_swap hX hY]
  split_ifs <;> rfl

theorem level_abs (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (h1p : 1 ≤ p)
    (hpk : p + 1 ≤ k) : |phi (change hX hY) p| ≤ Rc A hA c := by
  refine abs_le.2 ⟨?_, level_le hCert A X Y c hA hP hX hY h1p hpk⟩
  have h := level_le hCert A Y X c hA hP.symm hY hX h1p hpk
  rw [phi_swap hX hY] at h
  linarith

/-! ## 6. Constant signs -/

theorem sum_abs_le {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian)
    (hP : Principal X Y c) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) :
    |∑ i, change hX hY i| ≤ Rc A hA c := by
  have key : ∀ (X Y : Mat d k), Principal X Y c → ∀ (hX : (Xᴴ * A * X).IsHermitian)
      (hY : (Yᴴ * A * Y).IsHermitian), ∑ i, change hX hY i ≤ Rc A hA c := by
    intro X Y hP hX hY
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp [Rc]
    have hd : 0 < d := lt_of_lt_of_le hk (sp_isometry_le X hP.1)
    have hD : (X * Xᴴ - Y * Yᴴ).IsHermitian :=
      (isHermitian_mul_conjTranspose_self X).sub (isHermitian_mul_conjTranspose_self Y)
    have hmaj : Majorized (eigs _ hD) (spectralVector d c) := by
      rw [projectionSpectrum_proved X Y c hD hP]
      exact ⟨rfl, rfl, fun j _ => le_rfl⟩
    have h := trace_le_Rc X Y c hP A _ hA hD hd hmaj
    have htr : ∀ Z : Mat d k, (A * (Z * Zᴴ)).trace = (Zᴴ * A * Z).trace := by
      intro Z
      have h' := lk_tr_move A Z 1
      rwa [Matrix.mul_one, Matrix.one_mul] at h'
    have hsum : ∀ (H : Mat k k) (hH : H.IsHermitian),
        H.trace.re = ∑ i : Fin k, (eigs H hH).getD i.val 0 := by
      intro H hH
      rw [sp_trace_eq_eigs H hH, ← Fin.sum_univ_eq_sum_range (fun i => (eigs H hH).getD i 0) k]
    rw [Matrix.mul_sub, trace_sub, htr, htr, Complex.sub_re, hsum _ hX, hsum _ hY,
      ← Finset.sum_sub_distrib] at h
    exact h
  refine abs_le.2 ⟨?_, key X Y hP hX hY⟩
  have h := key Y X hP.symm hY hX
  simp only [change_swap hX hY, Finset.sum_neg_distrib] at h
  linarith

/-! ## 7. Every level, in any bases -/

theorem phi_abs_le_principal (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (hp : p ≤ k) :
    |phi (change hX hY) p| ≤ Rc A hA c := by
  by_cases h0 : p = 0
  · have h : phi (change hX hY) p = ∑ i, change hX hY i := by
      unfold phi
      refine Finset.sum_congr rfl fun i _ => if_pos ?_
      have := i.2
      omega
    rw [h]
    exact sum_abs_le A X Y c hA hP hX hY
  by_cases hk : p = k
  · have h : phi (change hX hY) p = -∑ i, change hX hY i := by
      unfold phi
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => if_neg ?_
      omega
    rw [h, abs_neg]
    exact sum_abs_le A X Y c hA hP hX hY
  exact level_abs hCert A X Y c hA hP hX hY (by omega) (by omega)

/-- Principal bases change neither the Ritz values nor the right side. -/
theorem phi_abs_le (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (hp : p ≤ k) : |phi (change hX hY) p| ≤ rhs hA hM k := by
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hP⟩ := principalChange_proved X Y hXX hYY
  have hform : ∀ (Z : Mat d k) (W : Mat k k),
      (Z * W)ᴴ * A * (Z * W) = Wᴴ * (Zᴴ * A * Z) * W := by
    intro Z W
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hX' := isHermitian_conjTranspose_mul_mul (X * U) hA
  have hY' := isHermitian_conjTranspose_mul_mul (Y * V) hA
  have heig : ∀ (Z : Mat d k) (W : Mat k k), Wᴴ * W = 1 → W * Wᴴ = 1 →
      ∀ (h1 : ((Z * W)ᴴ * A * (Z * W)).IsHermitian) (h2 : (Zᴴ * A * Z).IsHermitian)
      (i : Fin k), (eigs _ h1).getD i.val 0 = (eigs _ h2).getD i.val 0 := by
    intro Z W hW1 hW2 h1 h2 i
    have h3 := isHermitian_conjTranspose_mul_mul W h2
    rw [lk_eigs_congr (hform Z W) h1 h3]
    exact lk_eigs_unitary _ W hW1 hW2 h2 h3 i i.2
  have hchange : change hX' hY' = change hX hY := by
    funext i
    unfold Endpoint.change
    rw [heig X U hU1 hU2 hX' hX i, heig Y V hV1 hV2 hY' hY i]
  have hrhs : Rc A hA c = rhs hA hM k := by
    unfold Rc rhs
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk := Finset.mem_range.1 hj
    have hM' := isHermitian_conjTranspose_mul_self ((X * U)ᴴ * (Y * V))
    have h1 : (sines (X * U) (Y * V) hM').getD j 0 = sn c j := by
      have h := lk_sines_principal (X * U) (Y * V) c hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.1 hM' ⟨j, hjk⟩
      exact h.trans (sn_fin c ⟨j, hjk⟩).symm
    have h2 : ((X * U)ᴴ * (Y * V))ᴴ * ((X * U)ᴴ * (Y * V)) =
        Vᴴ * ((Xᴴ * Y)ᴴ * (Xᴴ * Y)) * V := by
      have h3 : (X * U)ᴴ * (Y * V) = Uᴴ * (Xᴴ * Y) * V := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      have h4 : (Uᴴ * (Xᴴ * Y) * V)ᴴ * (Uᴴ * (Xᴴ * Y) * V) =
          Vᴴ * ((Xᴴ * Y)ᴴ * ((U * Uᴴ) * (Xᴴ * Y))) * V := by
        rw [conjTranspose_mul, conjTranspose_mul Uᴴ, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [h3, h4, hU2, Matrix.one_mul]
    have h5 := isHermitian_conjTranspose_mul_mul V hM
    have h6 : (sines (X * U) (Y * V) hM').getD j 0 = (sines X Y hM).getD j 0 := by
      rw [lk_sines_getD _ _ hM' j hjk, lk_sines_getD _ _ hM j hjk, lk_eigs_congr h2 hM' h5,
        lk_eigs_unitary _ V hV1 hV2 hM h5 _ (by omega)]
    rw [← h1, h6]
  rw [← hchange, ← hrhs]
  exact phi_abs_le_principal hCert A (X * U) (Y * V) c hA hP hX' hY' hp

end

end OMA.S_g_knyazev_argentati_sine.Endpoint
