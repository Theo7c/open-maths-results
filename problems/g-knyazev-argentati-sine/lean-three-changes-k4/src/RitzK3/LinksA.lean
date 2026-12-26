/-
PARTIAL (k = 3 only). Compiles, no `sorry`.
Contents: LINK 1 (`reductionToSix_proved`) and step 5, the levels m = 1, 2
(`subsetBound_three_one_proved`, `subsetBound_three_two_proved`).
Helper names start with `lk`.
-/
import RitzK3.Spectral

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Real inner product, diagonal matrices -/

/-- Complex `d × k` matrices. -/
abbrev LkM (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ

/-- Real diagonal matrix, as a complex matrix. -/
abbrev lkD {ι : Type*} [DecidableEq ι] (c : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (c i : ℂ)

theorem lkD_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    lkD a * lkD b = lkD fun i => a i * b i := by
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => (Complex.ofReal_mul _ _).symm)

theorem lkD_star {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : (lkD a)ᴴ = lkD a := by
  rw [diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)

theorem lkD_herm {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : (lkD a).IsHermitian := lkD_star a

theorem lkD_one {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (h : ∀ i, a i = 1) : lkD a = 1 := by
  have h1 : (fun i => (a i : ℂ)) = fun _ => 1 := funext fun i => by rw [h i, Complex.ofReal_one]
  show diagonal (fun i => (a i : ℂ)) = 1
  rw [h1]
  exact diagonal_one

theorem lkD_app {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (i : ι) : lkD a i i = (a i : ℂ) :=
  diagonal_apply_eq _ _

theorem lkD_ne {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {i j : ι} (h : i ≠ j) : lkD a i j = 0 :=
  diagonal_apply_ne _ h

theorem lkD_neg {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : lkD (fun i => -a i) = -lkD a := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.neg_apply, lkD_app, lkD_app, Complex.ofReal_neg]
  · rw [Matrix.neg_apply, lkD_ne _ h, lkD_ne _ h, neg_zero]

/-- Real part of the complex inner product. -/
noncomputable def lkR {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℝ := (star v ⬝ᵥ w).re

/-- Squared norm. -/
noncomputable def lkN {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := lkR v v

section Vec

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem lkR_sum (v w : ι → ℂ) :
    lkR v w = ∑ i, ((v i).re * (w i).re + (v i).im * (w i).im) := by
  unfold lkR
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem lkN_sum (v : ι → ℂ) : lkN v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold lkN
  rw [lkR_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lkR_comm (v w : ι → ℂ) : lkR v w = lkR w v := by
  rw [lkR_sum, lkR_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lkN_nonneg (v : ι → ℂ) : 0 ≤ lkN v := by
  rw [lkN_sum]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem lkN_eq_zero (v : ι → ℂ) (h : lkN v ≤ 0) : v = 0 := by
  have h0 : ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) = 0 := by
    rw [← lkN_sum]
    exact le_antisymm h (lkN_nonneg v)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (by positivity : 0 ≤ (v i).re ^ 2 + (v i).im ^ 2))).1 h0
  funext i
  have h2 := h1 i (Finset.mem_univ i)
  have h3 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  have h4 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  exact Complex.ext h3 h4

theorem lkN_pos (v : ι → ℂ) (h : v ≠ 0) : 0 < lkN v := by
  by_contra hn
  exact h (lkN_eq_zero v (not_lt.1 hn))

theorem lkN_zero : lkN (0 : ι → ℂ) = 0 := by
  rw [lkN_sum]
  simp

theorem lkR_add (u v w : ι → ℂ) : lkR u (v + w) = lkR u v + lkR u w := by
  unfold lkR
  rw [dotProduct_add, Complex.add_re]

theorem lkR_sub (u v w : ι → ℂ) : lkR u (v - w) = lkR u v - lkR u w := by
  unfold lkR
  rw [dotProduct_sub, Complex.sub_re]

theorem lkR_neg (u v : ι → ℂ) : lkR u (-v) = -lkR u v := by
  unfold lkR
  rw [dotProduct_neg, Complex.neg_re]

theorem lkR_smul (r : ℝ) (u v : ι → ℂ) : lkR u ((r : ℂ) • v) = r * lkR u v := by
  unfold lkR
  rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem lkN_smul (r : ℝ) (v : ι → ℂ) : lkN ((r : ℂ) • v) = r ^ 2 * lkN v := by
  unfold lkN
  rw [lkR_smul, lkR_comm, lkR_smul]
  ring

theorem lkN_add (v w : ι → ℂ) : lkN (v + w) = lkN v + 2 * lkR v w + lkN w := by
  unfold lkN
  rw [lkR_add, lkR_comm (v + w) v, lkR_comm (v + w) w, lkR_add, lkR_add, lkR_comm w v]
  ring

theorem lkN_sub (v w : ι → ℂ) : lkN (v - w) = lkN v - 2 * lkR v w + lkN w := by
  unfold lkN
  rw [lkR_sub, lkR_comm (v - w) v, lkR_comm (v - w) w, lkR_sub, lkR_sub, lkR_comm w v]
  ring

theorem lkR_mulVec (M : Matrix ι κ ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    lkR v (M *ᵥ w) = lkR (Mᴴ *ᵥ v) w := by
  unfold lkR
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem lk_iso [DecidableEq κ] (P : Matrix ι κ ℂ) (hP : Pᴴ * P = 1) (v : κ → ℂ) :
    lkN (P *ᵥ v) = lkN v := by
  show lkR (P *ᵥ v) (P *ᵥ v) = lkR v v
  rw [lkR_mulVec, mulVec_mulVec, hP, one_mulVec]

theorem lk_bessel [DecidableEq κ] (P : Matrix ι κ ℂ) (hP : Pᴴ * P = 1) (v : ι → ℂ) :
    lkN (Pᴴ *ᵥ v) ≤ lkN v := by
  have h := lkN_nonneg (v - P *ᵥ (Pᴴ *ᵥ v))
  rw [lkN_sub, lkR_mulVec, lk_iso P hP] at h
  have h2 : lkR (Pᴴ *ᵥ v) (Pᴴ *ᵥ v) = lkN (Pᴴ *ᵥ v) := rfl
  rw [h2] at h
  linarith

theorem lk_gram (P : Matrix ι κ ℂ) (v : ι → ℂ) :
    lkR v ((P * Pᴴ) *ᵥ v) = lkN (Pᴴ *ᵥ v) := by
  rw [← mulVec_mulVec, lkR_mulVec]
  rfl

/-- Coordinate `a` of `M v`. -/
noncomputable def lkCo (M : Matrix ι κ ℂ) (a : ι) : (κ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj a ∘ₗ M.mulVecLin

theorem lkCo_apply (M : Matrix ι κ ℂ) (a : ι) (v : κ → ℂ) : lkCo M a v = (M *ᵥ v) a := rfl

theorem lk_ker_dim {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (φ : ι → E →ₗ[ℂ] ℂ) : Module.finrank ℂ E ≤
      Fintype.card ι + Module.finrank ℂ (LinearMap.ker (LinearMap.pi φ)) := by
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi φ)
  have h4 : Module.finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_pi ℂ
  have h3 : Module.finrank ℂ (LinearMap.range (LinearMap.pi φ)) ≤ Fintype.card ι := by
    rw [← h4]
    exact Submodule.finrank_le _
  omega

end Vec

/-! ## 2. Eigenvalue lists -/

theorem lk_eigs_congr {n : ℕ} {A B : LkM n n} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : eigs A hA = eigs B hB := by
  subst h
  rfl

theorem lk_spread_congr {n : ℕ} {A B : LkM n n} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (j : ℕ) : spread A hA j = spread B hB j := by
  subst h
  rfl

/-- Upper bound on eigenvalue number `i` from at most `i` linear constraints. -/
theorem lk_top_le {n : ℕ} {ι : Type*} [Fintype ι] (A : LkM n n) (hA : A.IsHermitian)
    (φ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ) (t : ℝ) (i : ℕ) (hi : i < n) (hc : Fintype.card ι ≤ i)
    (h : ∀ v, (∀ a, φ a v = 0) → lkR v (A *ᵥ v) ≤ t * lkN v) :
    (eigs A hA).getD i 0 ≤ t := by
  have h1 := lk_ker_dim φ
  rw [Module.finrank_fin_fun] at h1
  refine sp_courant_fischer_le A hA (LinearMap.ker (LinearMap.pi φ)) t i hi (by omega) ?_
  intro v hv
  have h0 : LinearMap.pi φ v = 0 := LinearMap.mem_ker.1 hv
  exact h v fun a => congrFun h0 a

/-- Comparison of two diagonalised matrices through their forms. -/
theorem lk_cmp {n : ℕ} (A B U W : LkM n n) (lam mu : Fin n → ℝ) (hlam : Antitone lam)
    (hmu : Antitone mu) (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) (hA : A = U * lkD lam * Uᴴ)
    (hB : B = W * lkD mu * Wᴴ) (h : ∀ v, lkR v (A *ᵥ v) ≤ lkR v (B *ᵥ v)) (i : Fin n) :
    lam i ≤ mu i := by
  have h1 := sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord U) (spCoord W) lam mu hlam hmu
    (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm U hU) (sp_coord_norm W hW) 0
    (fun v => by
      rw [sp_coord_form A U lam hA, sp_coord_form B W mu hB, zero_mul, add_zero]
      exact h v) i i le_rfl
  linarith

theorem lk_eigs_mono {n : ℕ} (A B : LkM n n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v, lkR v (A *ᵥ v) ≤ lkR v (B *ᵥ v)) (i : ℕ) (hi : i < n) :
    (eigs A hA).getD i 0 ≤ (eigs B hB).getD i 0 := by
  obtain ⟨U, lam, hlam, hgA, -, hU, hdA⟩ := sp_diag A hA
  obtain ⟨W, mu, hmu, hgB, -, hW, hdB⟩ := sp_diag B hB
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hgA ⟨i, hi⟩
  have h2 : (eigs B hB).getD i 0 = mu ⟨i, hi⟩ := hgB ⟨i, hi⟩
  rw [h1, h2]
  exact lk_cmp A B U W lam mu hlam hmu hU hW hdA hdB h ⟨i, hi⟩

/-- Any ordered diagonalisation shows the registry eigenvalues. -/
theorem lk_eigs_of_diag {n : ℕ} (A U : LkM n n) (hA : A.IsHermitian) (mu : Fin n → ℝ)
    (hmu : Antitone mu) (hU : U * Uᴴ = 1) (h : A = U * lkD mu * Uᴴ) (i : Fin n) :
    (eigs A hA).getD (i : ℕ) 0 = mu i := by
  obtain ⟨W, lam, hlam, hg, -, hW, hd⟩ := sp_diag A hA
  rw [hg i]
  exact le_antisymm (lk_cmp A A W U lam mu hlam hmu hW hU hd h (fun v => le_rfl) i)
    (lk_cmp A A U W mu lam hmu hlam hU hW h hd (fun v => le_rfl) i)

theorem lk_eigs_of_mono {n : ℕ} (A U : LkM n n) (hA : A.IsHermitian) (mu : Fin n → ℝ)
    (hmu : Monotone mu) (hU1 : Uᴴ * U = 1) (hU : U * Uᴴ = 1) (h : A = U * lkD mu * Uᴴ)
    (i : Fin n) : (eigs A hA).getD (i : ℕ) 0 = mu (Fin.rev i) := by
  obtain ⟨-, g2, g3⟩ := sp_diag_reindex A U mu Fin.revPerm hU1 hU h
  exact lk_eigs_of_diag A _ hA (fun j => mu (Fin.revPerm j))
    (fun a b hab => hmu (Fin.rev_le_rev.2 hab)) g2 g3 i

theorem lk_eigs_neg {n : ℕ} (A : LkM n n) (hA : A.IsHermitian) (hA' : (-A).IsHermitian) (i : ℕ)
    (hi : i < n) : (eigs (-A) hA').getD i 0 = -(eigs A hA).getD (n - 1 - i) 0 := by
  obtain ⟨U, lam, hlam, hg, hU1, hU2, hd⟩ := sp_diag A hA
  have hd' : -A = U * lkD (fun i => -lam i) * Uᴴ := by
    rw [lkD_neg, Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg hd
  have h1 := lk_eigs_of_mono (-A) U hA' (fun i => -lam i) (fun a b hab => neg_le_neg (hlam hab))
    hU1 hU2 hd' ⟨i, hi⟩
  have h2 := hg (Fin.rev ⟨i, hi⟩)
  have h3 : ((Fin.rev (⟨i, hi⟩ : Fin n) : Fin n) : ℕ) = n - 1 - i := by
    rw [Fin.val_rev]
    show n - (i + 1) = n - 1 - i
    omega
  rw [h3] at h2
  rw [h2]
  exact h1

/-- Lower bound on the eigenvalue number `i` from the bottom. -/
theorem lk_bot_ge {n : ℕ} {ι : Type*} [Fintype ι] (A : LkM n n) (hA : A.IsHermitian)
    (φ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ) (t : ℝ) (i : ℕ) (hi : i < n) (hc : Fintype.card ι ≤ i)
    (h : ∀ v, (∀ a, φ a v = 0) → t * lkN v ≤ lkR v (A *ᵥ v)) :
    t ≤ (eigs A hA).getD (n - 1 - i) 0 := by
  have h1 := lk_top_le (-A) hA.neg φ (-t) i hi hc fun v hv => by
    rw [neg_mulVec, lkR_neg, neg_mul]
    exact neg_le_neg (h v hv)
  rw [lk_eigs_neg A hA] at h1
  · linarith
  · exact hi

/-- Unitary change of basis. -/
theorem lk_eigs_unitary {n : ℕ} (B U : LkM n n) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hB : B.IsHermitian) (hB' : (Uᴴ * B * U).IsHermitian) (i : ℕ) (hi : i < n) :
    (eigs (Uᴴ * B * U) hB').getD i 0 = (eigs B hB).getD i 0 := by
  obtain ⟨W, lam, hlam, hg, hW1, hW2, hd⟩ := sp_diag B hB
  have h1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W, hW2, Matrix.one_mul, hU1]
  have h2 : Uᴴ * B * U = (Uᴴ * W) * lkD lam * (Uᴴ * W)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hd]
    simp only [Matrix.mul_assoc]
  have h3 := lk_eigs_of_diag _ (Uᴴ * W) hB' lam hlam h1 h2 ⟨i, hi⟩
  exact h3.trans (hg ⟨i, hi⟩).symm

theorem lk_eigs_diag_mono {n : ℕ} (mu : Fin n → ℝ) (hmu : Monotone mu) (h : (lkD mu).IsHermitian)
    (i : Fin n) : (eigs (lkD mu) h).getD (i : ℕ) 0 = mu (Fin.rev i) :=
  lk_eigs_of_mono (lkD mu) 1 h mu hmu (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]) i

/-! ## 3. Sines -/

theorem lk_sines_eq {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    sines X Y hM = ((eigs _ hM).reverse).map fun μ => Real.sqrt (1 - μ) := by
  unfold sines eigs
  rw [List.reverse_reverse]

theorem lk_list_rev (L : List ℝ) (f : ℝ → ℝ) (n j : ℕ) (hL : L.length = n) (hj : j < n) :
    ((L.reverse).map f).getD j 0 = f (L.getD (n - 1 - j) 0) := by
  subst hL
  have h1 : j < ((L.reverse).map f).length := by
    rw [List.length_map, List.length_reverse]
    exact hj
  have h2 : L.length - 1 - j < L.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_map,
    List.getElem_reverse]

theorem lk_sines_getD {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (j : ℕ) (hj : j < k) :
    (sines X Y hM).getD j 0 = Real.sqrt (1 - (eigs _ hM).getD (k - 1 - j) 0) := by
  rw [lk_sines_eq]
  exact lk_list_rev _ _ k j (eigs_length _ hM) hj

theorem lk_sines_nonneg {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (j : ℕ) (hj : j < k) : 0 ≤ (sines X Y hM).getD j 0 := by
  rw [lk_sines_getD X Y hM j hj]
  exact Real.sqrt_nonneg _

theorem lk_sines_congr {d e k : ℕ} (X Y : LkM d k) (X' Y' : LkM e k) (h : X'ᴴ * Y' = Xᴴ * Y)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hM' : ((X'ᴴ * Y')ᴴ * (X'ᴴ * Y')).IsHermitian) :
    sines X' Y' hM' = sines X Y hM := by
  rw [lk_sines_eq, lk_sines_eq, lk_eigs_congr (by rw [h]) hM' hM]

/-- Sines in principal bases. -/
theorem lk_sines_principal {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (j : Fin k) :
    (sines X Y hM).getD (j : ℕ) 0 = Real.sqrt (1 - c j ^ 2) := by
  have h1 : (Xᴴ * Y)ᴴ * (Xᴴ * Y) = lkD fun i => c i ^ 2 := by
    rw [hXY, lkD_star, lkD_mul]
    exact congrArg lkD (funext fun i => (sq (c i)).symm)
  have h2 : Monotone fun i => c i ^ 2 := fun a b hab => pow_le_pow_left₀ (hc0 a) (hc hab) 2
  have h3 := lk_eigs_diag_mono (fun i => c i ^ 2) h2 (lkD_herm _) (Fin.rev j)
  rw [Fin.rev_rev, Fin.val_rev] at h3
  rw [lk_sines_getD X Y hM j j.2, lk_eigs_congr h1 hM (lkD_herm _),
    show k - 1 - (j : ℕ) = k - ((j : ℕ) + 1) by omega, h3]

/-! ## 4. LINK 1: reduction to dimension 6 -/

/-- Columns of a unitary form an isometry. -/
theorem lk_isom_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (f : κ → ι) (hf : Function.Injective f) :
    (U.submatrix id f)ᴴ * U.submatrix id f = 1 := by
  ext i j
  have h1 : ((U.submatrix id f)ᴴ * U.submatrix id f) i j = (Uᴴ * U) (f i) (f j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h1, hU, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg f h)]
  · rw [if_neg h, if_neg fun h' => h (hf h')]

theorem lk_row_zero {ι : Type*} [Fintype ι] (w : ι → ℂ) (h : (∑ a, w a * star (w a)).re ≤ 0) :
    ∀ a, w a = 0 := by
  have h1 : lkN w = (∑ a, w a * star (w a)).re := by
    show (star w ⬝ᵥ w).re = _
    rw [dotProduct_comm]
    rfl
  have h2 := lkN_eq_zero w (h1.le.trans h)
  exact fun a => congrFun h2 a

/-- `card ι` vectors lie in the range of an isometry with `n ≥ card ι` columns. -/
theorem lk_compress {d n : ℕ} {ι : Type*} [Fintype ι] (W : Matrix (Fin d) ι ℂ)
    (hn : Fintype.card ι ≤ n) (hnd : n ≤ d) :
    ∃ Q : LkM d n, Qᴴ * Q = 1 ∧ Q * (Qᴴ * W) = W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnd
  have hH : (W * Wᴴ).IsHermitian := isHermitian_mul_conjTranspose_self W
  obtain ⟨U, lam, -, hg, hU1, hU2, hd⟩ := sp_diag (W * Wᴴ) hH
  have hlam : ∀ j : Fin (n + k), n ≤ (j : ℕ) → lam j ≤ 0 := by
    intro j hj
    rw [← hg j]
    refine lk_top_le _ hH (fun a : ι => lkCo Wᴴ a) 0 j j.2 (hn.trans hj) ?_
    intro v hv
    have h0 : Wᴴ *ᵥ v = 0 := funext fun a => hv a
    rw [lk_gram, h0, lkN_zero, zero_mul]
  have hrow : ∀ j : Fin (n + k), n ≤ (j : ℕ) → ∀ a, (Uᴴ * W) j a = 0 := by
    intro j hj
    have h1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = lkD lam := by
      have h2 : (Uᴴ * W) * (Uᴴ * W)ᴴ = Uᴴ * (W * Wᴴ) * U := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      have h3 : Uᴴ * (U * lkD lam * Uᴴ) * U = (Uᴴ * U) * lkD lam * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hd, h3, hU1, Matrix.one_mul, Matrix.mul_one]
    have h4 : ((Uᴴ * W) * (Uᴴ * W)ᴴ) j j = (lam j : ℂ) := by
      rw [h1]
      exact diagonal_apply_eq _ j
    rw [Matrix.mul_apply] at h4
    refine lk_row_zero (fun a => (Uᴴ * W) j a) ?_
    have h5 : (∑ a, (Uᴴ * W) j a * star ((Uᴴ * W) j a)) = (lam j : ℂ) := h4
    rw [h5, Complex.ofReal_re]
    exact hlam j hj
  refine ⟨U.submatrix id (Fin.castAdd k), lk_isom_sub U hU1 _ (Fin.castAdd_injective n k), ?_⟩
  ext i a
  have h1 : W i a = (U * (Uᴴ * W)) i a := by
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [h1, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have h2 : ∑ j : Fin k, U i (Fin.natAdd n j) * (Uᴴ * W) (Fin.natAdd n j) a = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hrow (Fin.natAdd n j) (Nat.le_add_right n (j : ℕ)) a, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ((U.submatrix id (Fin.castAdd k))ᴴ * W) j a = (Uᴴ * W) (Fin.castAdd k j) a := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h3]
  rfl

/-- Two families at once. -/
theorem lk_compress_two {d n p q : ℕ} (X : LkM d p) (Y : LkM d q) (hn : p + q ≤ n)
    (hnd : n ≤ d) :
    ∃ Q : LkM d n, Qᴴ * Q = 1 ∧ Q * (Qᴴ * X) = X ∧ Q * (Qᴴ * Y) = Y := by
  obtain ⟨Q, hQ, h⟩ := lk_compress (n := n) (fromCols X Y)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hn) hnd
  refine ⟨Q, hQ, ?_, ?_⟩
  · ext i a
    have h1 := congrFun (congrFun h i) (Sum.inl a)
    rw [Matrix.mul_apply] at h1 ⊢
    exact h1
  · ext i a
    have h1 := congrFun (congrFun h i) (Sum.inr a)
    rw [Matrix.mul_apply] at h1 ⊢
    exact h1

/-- Data compressed to a space that contains the frames are unchanged. -/
theorem lk_compress_form {d n p q : ℕ} (A : LkM d d) (Q : LkM d n) (X : LkM d p) (Y : LkM d q)
    (hX : Q * (Qᴴ * X) = X) (hY : Q * (Qᴴ * Y) = Y) :
    (Qᴴ * X)ᴴ * (Qᴴ * A * Q) * (Qᴴ * Y) = Xᴴ * A * Y := by
  have h : (Qᴴ * X)ᴴ * (Qᴴ * A * Q) * (Qᴴ * Y) = (Q * (Qᴴ * X))ᴴ * A * (Q * (Qᴴ * Y)) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h, hX, hY]

theorem lk_compress_gram {d n p q : ℕ} (Q : LkM d n) (X : LkM d p) (Y : LkM d q)
    (hY : Q * (Qᴴ * Y) = Y) : (Qᴴ * X)ᴴ * (Qᴴ * Y) = Xᴴ * Y := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hY]

/-- The padding `Q A Q* + mu (1 - Q Q*)`. -/
noncomputable def lkPad {D r : ℕ} (Q : LkM D r) (A : LkM r r) (mu : ℝ) : LkM D D :=
  Q * A * Qᴴ + (mu : ℂ) • (1 - Q * Qᴴ)

theorem lkPad_neg {D r : ℕ} (Q : LkM D r) (A : LkM r r) (mu : ℝ) :
    lkPad Q (-A) (-mu) = -lkPad Q A mu := by
  unfold lkPad
  rw [Matrix.mul_neg, Matrix.neg_mul, Complex.ofReal_neg, neg_smul, neg_add]

theorem lkPad_herm {D r : ℕ} (Q : LkM D r) (A : LkM r r) (hA : A.IsHermitian) (mu : ℝ) :
    (lkPad Q A mu).IsHermitian := by
  have h1 : (Q * A * Qᴴ)ᴴ = Q * A * Qᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have h2 : (Q * Qᴴ)ᴴ = Q * Qᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  show (lkPad Q A mu)ᴴ = lkPad Q A mu
  unfold lkPad
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, h1, h2]
  congr 2
  exact Complex.conj_ofReal mu

theorem lkPad_compress {D r : ℕ} (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r) (mu : ℝ) :
    Qᴴ * lkPad Q A mu * Q = A := by
  unfold lkPad
  have h1 : Qᴴ * (Q * A * Qᴴ) * Q = (Qᴴ * Q) * A * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
  have h2 : Qᴴ * (1 - Q * Qᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, h2, smul_zero, Matrix.zero_mul, add_zero,
    h1, hQ, Matrix.one_mul, Matrix.mul_one]

theorem lkPad_form {D r : ℕ} (Q : LkM D r) (A : LkM r r) (mu : ℝ) (v : Fin D → ℂ) :
    lkR v (lkPad Q A mu *ᵥ v) =
      lkR (Qᴴ *ᵥ v) (A *ᵥ (Qᴴ *ᵥ v)) + mu * (lkN v - lkN (Qᴴ *ᵥ v)) := by
  unfold lkPad
  rw [add_mulVec, lkR_add, smul_mulVec, lkR_smul, sub_mulVec, lkR_sub, one_mulVec, lk_gram,
    ← mulVec_mulVec, ← mulVec_mulVec, lkR_mulVec]
  rfl

/-- Padding below an eigenvalue does not raise it. -/
theorem lk_pad_top {D r : ℕ} (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r) (hA : A.IsHermitian)
    (mu : ℝ) (hP : (lkPad Q A mu).IsHermitian) (i : ℕ) (hi : i < r)
    (hmu : mu ≤ (eigs A hA).getD i 0) :
    (eigs (lkPad Q A mu) hP).getD i 0 ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hg, -, hU, hd⟩ := sp_diag A hA
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hg ⟨i, hi⟩
  rw [h1] at hmu ⊢
  refine lk_top_le _ hP (fun a : Fin i => lkCo (Uᴴ * Qᴴ) ⟨a, a.2.trans hi⟩) _ i
    (hi.trans_le (sp_isometry_le Q hQ)) (by rw [Fintype.card_fin]) ?_
  intro v hv
  have h2 := sp_window_upper (spCoord U) lam hlam (Qᴴ *ᵥ v) ⟨i, hi⟩ (by
    intro j hj
    have hji : (j : ℕ) < i := Fin.lt_def.1 (Finset.mem_Iio.1 hj)
    have h3 : ((Uᴴ * Qᴴ) *ᵥ v) j = 0 := hv ⟨j, hji⟩
    rw [← mulVec_mulVec] at h3
    exact h3)
  rw [sp_coord_norm U hU, sp_coord_form A U lam hd] at h2
  have h4 : lkR (Qᴴ *ᵥ v) (A *ᵥ (Qᴴ *ᵥ v)) ≤ lam ⟨i, hi⟩ * lkN (Qᴴ *ᵥ v) := h2
  have h5 := mul_le_mul_of_nonneg_right hmu (sub_nonneg.2 (lk_bessel Q hQ v))
  rw [lkPad_form]
  linarith

theorem lk_pad_bot {D r : ℕ} (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r) (hA : A.IsHermitian)
    (mu : ℝ) (hP : (lkPad Q A mu).IsHermitian) (i : ℕ) (hi : i < r)
    (hmu : (eigs A hA).getD (r - 1 - i) 0 ≤ mu) :
    (eigs A hA).getD (r - 1 - i) 0 ≤ (eigs (lkPad Q A mu) hP).getD (D - 1 - i) 0 := by
  have hD := sp_isometry_le Q hQ
  have hP' : (lkPad Q (-A) (-mu)).IsHermitian := lkPad_herm Q (-A) hA.neg (-mu)
  have h1 := lk_pad_top Q hQ (-A) hA.neg (-mu) hP' i hi (by
    rw [lk_eigs_neg A hA _ i hi]
    exact neg_le_neg hmu)
  rw [lk_eigs_neg A hA _ i hi, lk_eigs_congr (lkPad_neg Q A mu) hP' hP.neg,
    lk_eigs_neg (lkPad Q A mu) hP _ i (hi.trans_le hD)] at h1
  linarith

/-- **Padding at the median does not increase spreads.** -/
theorem lk_pad_spread {D r : ℕ} (hr : 0 < r) (Q : LkM D r) (hQ : Qᴴ * Q = 1) (A : LkM r r)
    (hA : A.IsHermitian) (hP : (lkPad Q A ((eigs A hA).getD (r / 2) 0)).IsHermitian) (j : ℕ) :
    spread _ hP j ≤ spread A hA j := by
  have hD := sp_isometry_le Q hQ
  by_cases hj : 1 ≤ j ∧ 2 * j ≤ D
  · by_cases hjr : 2 * j ≤ r
    · have h1 := lk_pad_top Q hQ A hA _ hP (j - 1) (by omega)
        (sp_getD_antitone A hA (j - 1) (r / 2) (by omega) (by omega))
      have h2 := lk_pad_bot Q hQ A hA _ hP (j - 1) (by omega)
        (sp_getD_antitone A hA (r / 2) (r - 1 - (j - 1)) (by omega) (by omega))
      rw [show r - 1 - (j - 1) = r - j by omega, show D - 1 - (j - 1) = D - j by omega] at h2
      unfold spread
      rw [if_pos hj, if_pos ⟨hj.1, hjr⟩]
      linarith
    · have h1 := lk_pad_top Q hQ A hA _ hP (r / 2) (by omega) le_rfl
      have h2 := lk_pad_bot Q hQ A hA _ hP (r - 1 - r / 2) (by omega)
        (by rw [show r - 1 - (r - 1 - r / 2) = r / 2 by omega])
      rw [show r - 1 - (r - 1 - r / 2) = r / 2 by omega,
        show D - 1 - (r - 1 - r / 2) = D - r + r / 2 by omega] at h2
      have h3 := sp_getD_antitone _ hP (r / 2) (j - 1) (by omega) (by omega)
      have h4 := sp_getD_antitone _ hP (D - j) (D - r + r / 2) (by omega) (by omega)
      rw [sp_spread_of_not A hA j (by omega)]
      unfold spread
      rw [if_pos hj]
      linarith
  · rw [sp_spread_of_not _ hP j hj]
    exact sp_spread_nonneg A hA j

/-- Transfer of the total bound between two sets of data with the same Ritz data. -/
theorem lk_transfer {d e : ℕ} (L : ℝ) (hL : 0 ≤ L) (hT : TotalBound e L)
    (A : LkM d d) (X Y : LkM d 3) (A' : LkM e e) (X' Y' : LkM e 3)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hA' : A'.IsHermitian)
    (hXX : X'ᴴ * X' = 1) (hYY : Y'ᴴ * Y' = 1) (h1 : X'ᴴ * A' * X' = Xᴴ * A * X)
    (h2 : Y'ᴴ * A' * Y' = Yᴴ * A * Y) (h3 : X'ᴴ * Y' = Xᴴ * Y)
    (hs : ∀ j, spread A' hA' j ≤ spread A hA j) :
    total A X Y hX hY ≤ L * bound A X Y hA hM := by
  have hX' := isHermitian_conjTranspose_mul_mul X' hA'
  have hY' := isHermitian_conjTranspose_mul_mul Y' hA'
  have hM' := isHermitian_conjTranspose_mul_self (X'ᴴ * Y')
  have h := hT A' X' Y' hA' hX' hY' hM' hXX hYY
  have ht : total A' X' Y' hX' hY' = total A X Y hX hY := by
    unfold total
    rw [lk_eigs_congr h1 hX' hX, lk_eigs_congr h2 hY' hY]
  have hb : bound A' X' Y' hA' hM' ≤ bound A X Y hA hM := by
    unfold bound
    rw [lk_sines_congr X Y X' Y' h3 hM hM']
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hs (j + 1))
      (lk_sines_nonneg X Y hM j (Finset.mem_range.1 hj))
  rw [ht] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb hL)

/-- **LINK 1**, with any nonnegative constant. -/
theorem lk_reduction (L : ℝ) (hL : 0 ≤ L) (h6 : TotalBound 6 L) (d : ℕ) : TotalBound d L := by
  intro A X Y hA hX hY hM hXX hYY
  rcases le_total 6 d with hd | hd
  · obtain ⟨Q, hQ, hQX, hQY⟩ := lk_compress_two (n := 6) X Y (by norm_num) hd
    have hA' := isHermitian_conjTranspose_mul_mul Q hA
    exact lk_transfer L hL h6 A X Y (Qᴴ * A * Q) (Qᴴ * X) (Qᴴ * Y) hA hX hY hM hA'
      ((lk_compress_gram Q X X hQX).trans hXX) ((lk_compress_gram Q Y Y hQY).trans hYY)
      (lk_compress_form A Q X X hQX hQX) (lk_compress_form A Q Y Y hQY hQY)
      (lk_compress_gram Q X Y hQY) (fun j => spread_compression_proved A hA Q hQ hA' j)
  · have h3 := three_le_of_isometry X hXX
    obtain ⟨Q, hQ⟩ : ∃ Q : LkM 6 d, Qᴴ * Q = 1 :=
      ⟨_, lk_isom_sub (1 : LkM 6 6) (by rw [conjTranspose_one, Matrix.one_mul]) (Fin.castLE hd)
        (Fin.castLE_injective hd)⟩
    have hP := lkPad_herm Q A hA ((eigs A hA).getD (d / 2) 0)
    have hg : ∀ {p q : ℕ} (Z : LkM d p) (W : LkM d q), (Q * Z)ᴴ * (Q * W) = Zᴴ * W := by
      intro p q Z W
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
    have hf : ∀ Z : LkM d 3, (Q * Z)ᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * (Q * Z) =
        Zᴴ * A * Z := by
      intro Z
      have h1 : (Q * Z)ᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * (Q * Z) =
          Zᴴ * (Qᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * Q) * Z := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [h1, lkPad_compress Q hQ]
    exact lk_transfer L hL h6 A X Y _ (Q * X) (Q * Y) hA hX hY hM hP ((hg X X).trans hXX)
      ((hg Y Y).trans hYY) (hf X) (hf Y) (hg X Y)
      (fun j => lk_pad_spread (by omega) Q hQ A hA hP j)

/-- **LINK 1** (statement `ReductionToSix`). -/
theorem reductionToSix_proved : ReductionToSix :=
  fun h d => lk_reduction 1 zero_le_one h d


/-! ## 5. Matrices as families in Euclidean space, singular values -/

/-- Column `j` of `F` as a vector of Euclidean space. -/
noncomputable def lkVec {ι κ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (j : κ) :
    EuclideanSpace ℂ ι := WithLp.toLp 2 fun s => F s j

/-- The matrix whose columns are the given vectors. -/
noncomputable def lkMat {ι κ : Type*} [Fintype ι] (u : κ → EuclideanSpace ℂ ι) :
    Matrix ι κ ℂ := Matrix.of fun s j => (u j).ofLp s

theorem lkVec_mat {ι κ : Type*} [Fintype ι] (u : κ → EuclideanSpace ℂ ι) :
    lkVec (lkMat u) = u := rfl

theorem lk_inner_vec {ι κ μ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (G : Matrix ι μ ℂ) (i : κ)
    (j : μ) : inner ℂ (lkVec F i) (lkVec G j) = (Fᴴ * G) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.mul_apply]
  rfl

theorem lk_orth {ι κ : Type*} [Fintype ι] [DecidableEq κ] (F : Matrix ι κ ℂ) :
    Orthonormal ℂ (lkVec F) ↔ Fᴴ * F = 1 := by
  constructor
  · intro h
    ext i j
    have h1 := orthonormal_iff_ite.1 h i j
    rw [lk_inner_vec] at h1
    rw [h1, Matrix.one_apply]
  · intro h
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [lk_inner_vec, h, Matrix.one_apply]

/-- Squared norm of a column. -/
theorem lk_col {ι κ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (j : κ) :
    lkN (fun s => F s j) = ((Fᴴ * F) j j).re := by
  rw [Matrix.mul_apply]
  rfl

theorem lk_svd {n : ℕ} (M : LkM n n) : ∃ (U V : LkM n n) (c : Fin n → ℝ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Monotone c ∧ (∀ i, 0 ≤ c i) ∧
      Uᴴ * M * V = lkD c := by
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  obtain ⟨V, lam, hlam, -, hV1, hV2, hd⟩ := sp_diag (-(Mᴴ * M)) hH.neg
  have hG : (M * V)ᴴ * (M * V) = lkD fun i => -lam i := by
    have h1 : (M * V)ᴴ * (M * V) = -(Vᴴ * (-(Mᴴ * M)) * V) := by
      rw [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      simp only [Matrix.mul_assoc]
    have h2 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hd, h2, hV1, Matrix.one_mul, Matrix.mul_one, lkD_neg]
  have hcol : ∀ j, lkN (fun s => (M * V) s j) = -lam j := by
    intro j
    have h1 : ((M * V)ᴴ * (M * V)) j j = ((-lam j : ℝ) : ℂ) := by
      rw [hG]
      exact diagonal_apply_eq _ j
    rw [lk_col, h1, Complex.ofReal_re]
  have hneg : ∀ j, 0 ≤ -lam j := fun j => by
    rw [← hcol j]
    exact lkN_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ j, c j = Real.sqrt (-lam j) := ⟨_, fun j => rfl⟩
  have hc2 : ∀ j, c j ^ 2 = -lam j := fun j => by rw [hc j, Real.sq_sqrt (hneg j)]
  have hF : (M * V * lkD fun j => (c j)⁻¹)ᴴ * (M * V * lkD fun j => (c j)⁻¹) =
      lkD fun j => (c j)⁻¹ * -lam j * (c j)⁻¹ := by
    have h1 : (M * V * lkD fun j => (c j)⁻¹)ᴴ * (M * V * lkD fun j => (c j)⁻¹) =
        (lkD fun j => (c j)⁻¹) * ((M * V)ᴴ * (M * V)) * lkD fun j => (c j)⁻¹ := by
      rw [conjTranspose_mul (M * V), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hG, lkD_mul, lkD_mul]
  have horth : Orthonormal ℂ ((({j | c j ≠ 0} : Set (Fin n))).domRestrict
      (lkVec (M * V * lkD fun j => (c j)⁻¹))) := by
    classical
    refine orthonormal_iff_ite.2 fun i j => ?_
    have h1 := lk_inner_vec (M * V * lkD fun j => (c j)⁻¹) (M * V * lkD fun j => (c j)⁻¹)
      (i : Fin n) (j : Fin n)
    rw [hF] at h1
    refine h1.trans ?_
    by_cases hij : i = j
    · subst hij
      have h2 : c i ≠ 0 := i.2
      have h3 : (c i)⁻¹ * -lam i * (c i)⁻¹ = 1 := by
        rw [← hc2]
        field_simp
      rw [if_pos rfl, lkD_app, h3, Complex.ofReal_one]
    · rw [if_neg hij, lkD_ne _ fun h => hij (Subtype.ext h)]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n))
  have hU1 : (lkMat b)ᴴ * lkMat b = 1 := (lk_orth (lkMat b)).1 b.orthonormal
  have hU2 : lkMat b * (lkMat b)ᴴ = 1 := mul_eq_one_comm.1 hU1
  have hkey : M * V = lkMat b * lkD c := by
    ext s j
    rw [mul_diagonal]
    by_cases h0 : c j = 0
    · have h1 : lkN (fun s => (M * V) s j) ≤ 0 := by
        rw [hcol j, ← hc2 j, h0]
        norm_num
      have h2 := congrFun (lkN_eq_zero _ h1) s
      rw [h0, Complex.ofReal_zero, mul_zero]
      exact h2
    · have h1 : b j = lkVec (M * V * lkD fun j => (c j)⁻¹) j := hb j h0
      have h2 : lkMat b s j = (M * V * lkD fun j => (c j)⁻¹) s j := by
        show (b j).ofLp s = _
        rw [h1]
        rfl
      rw [h2, mul_diagonal, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0,
        Complex.ofReal_one, mul_one]
  refine ⟨lkMat b, V, c, hU1, hU2, hV1, hV2, ?_, fun i => ?_, ?_⟩
  · intro i j hij
    rw [hc i, hc j]
    exact Real.sqrt_le_sqrt (neg_le_neg (hlam hij))
  · rw [hc i]
    exact Real.sqrt_nonneg _
  · rw [Matrix.mul_assoc, hkey, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

theorem lk_cos_symm {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (h : Xᴴ * Y = lkD c) :
    Yᴴ * X = lkD c := by
  have h1 := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, lkD_star] at h1
  exact h1

/-- `(X - Y)* (X - Y) = 2 - 2 C`. -/
theorem lk_diff_gram {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) :
    (X - Y)ᴴ * (X - Y) = lkD fun i => 2 - 2 * c i := by
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hX, hY, h,
    lk_cos_symm X Y c h]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq]
    push_cast
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, diagonal_apply_ne _ hij]
    ring

theorem lk_cos_le {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) (i : Fin k) : c i ≤ 1 := by
  have h1 := lkN_nonneg fun s => (X - Y) s i
  have h2 : ((X - Y)ᴴ * (X - Y)) i i = ((2 - 2 * c i : ℝ) : ℂ) := by
    rw [lk_diff_gram X Y c hX hY h]
    exact diagonal_apply_eq _ i
  rw [lk_col, h2, Complex.ofReal_re] at h1
  linarith

/-- **Principal bases.** -/
theorem lk_principal {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    ∃ (X' Y' : LkM d 3) (c : Fin 3 → ℝ), X'ᴴ * X' = 1 ∧ Y'ᴴ * Y' = 1 ∧ X'ᴴ * Y' = lkD c ∧
      Monotone c ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧
      (∀ (A : LkM d d), A.IsHermitian → ∀ (h1 : (X'ᴴ * A * X').IsHermitian)
        (h2 : (Xᴴ * A * X).IsHermitian) (i : ℕ), i < 3 →
        (eigs _ h1).getD i 0 = (eigs _ h2).getD i 0) ∧
      (∀ (A : LkM d d), A.IsHermitian → ∀ (h1 : (Y'ᴴ * A * Y').IsHermitian)
        (h2 : (Yᴴ * A * Y).IsHermitian) (i : ℕ), i < 3 →
        (eigs _ h1).getD i 0 = (eigs _ h2).getD i 0) ∧
      ∀ (h1 : ((X'ᴴ * Y')ᴴ * (X'ᴴ * Y')).IsHermitian) (h2 : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
        (j : ℕ), j < 3 → (sines X' Y' h1).getD j 0 = (sines X Y h2).getD j 0 := by
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hc, hc0, hd⟩ := lk_svd (Xᴴ * Y)
  have hiso : ∀ (Z : LkM d 3) (W : LkM 3 3), Zᴴ * Z = 1 → Wᴴ * W = 1 →
      (Z * W)ᴴ * (Z * W) = 1 := by
    intro Z W hZ hW
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul, hW]
  have hform : ∀ (A : LkM d d) (Z : LkM d 3) (W : LkM 3 3),
      (Z * W)ᴴ * A * (Z * W) = Wᴴ * (Zᴴ * A * Z) * W := by
    intro A Z W
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hXY : (X * U)ᴴ * (Y * V) = lkD c := by
    rw [← hd, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have heig : ∀ (Z : LkM d 3) (W : LkM 3 3), Wᴴ * W = 1 → W * Wᴴ = 1 → ∀ (A : LkM d d),
      A.IsHermitian → ∀ (h1 : ((Z * W)ᴴ * A * (Z * W)).IsHermitian)
      (h2 : (Zᴴ * A * Z).IsHermitian) (i : ℕ), i < 3 →
      (eigs _ h1).getD i 0 = (eigs _ h2).getD i 0 := by
    intro Z W hW1 hW2 A _ h1 h2 i hi
    have h3 := isHermitian_conjTranspose_mul_mul W h2
    rw [lk_eigs_congr (hform A Z W) h1 h3]
    exact lk_eigs_unitary _ W hW1 hW2 h2 h3 i hi
  refine ⟨X * U, Y * V, c, hiso X U hX hU1, hiso Y V hY hV1, hXY, hc, hc0,
    lk_cos_le _ _ c (hiso X U hX hU1) (hiso Y V hY hV1) hXY, heig X U hU1 hU2,
    heig Y V hV1 hV2, ?_⟩
  intro h1 h2 j hj
  have h3 : ((X * U)ᴴ * (Y * V))ᴴ * ((X * U)ᴴ * (Y * V)) =
      Vᴴ * ((Xᴴ * Y)ᴴ * (Xᴴ * Y)) * V := by
    have h4 : (X * U)ᴴ * (Y * V) = Uᴴ * (Xᴴ * Y) * V := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h5 : (Uᴴ * (Xᴴ * Y) * V)ᴴ * (Uᴴ * (Xᴴ * Y) * V) =
        Vᴴ * ((Xᴴ * Y)ᴴ * ((U * Uᴴ) * (Xᴴ * Y))) * V := by
      rw [conjTranspose_mul, conjTranspose_mul Uᴴ, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h4, h5, hU2, Matrix.one_mul]
  have h6 := isHermitian_conjTranspose_mul_mul V h2
  rw [lk_sines_getD _ _ h1 j hj, lk_sines_getD _ _ h2 j hj, lk_eigs_congr h3 h1 h6,
    lk_eigs_unitary _ V hV1 hV2 h2 h6 _ (by omega)]

/-! ## 6. Transport for the pair `H`, `K` (Lemma A in matrix form) -/

/-- A matrix as an operator between Euclidean spaces. -/
noncomputable def lkOp {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) :
    EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (B *ᵥ x.ofLp)
  map_add' x y := by
    rw [WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]
  map_smul' r x := by
    rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]

theorem lkOp_vec {ι κ μ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) (F : Matrix κ μ ℂ)
    (j : μ) : lkOp B (lkVec F j) = lkVec (B * F) j := rfl

theorem lkOp_symm {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (lkOp B).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm _ (star x.ofLp)]
  show star (B *ᵥ x.ofLp) ⬝ᵥ y.ofLp = star x.ofLp ⬝ᵥ (B *ᵥ y.ofLp)
  rw [star_mulVec, hB.eq, dotProduct_mulVec]

theorem lk_mem_span {ι κ : Type*} [Fintype ι] [Fintype κ] (F : Matrix ι κ ℂ)
    (x : EuclideanSpace ℂ ι) : x ∈ Submodule.span ℂ (Set.range (lkVec F)) ↔
      ∃ z : κ → ℂ, ∀ s, x.ofLp s = (F *ᵥ z) s := by
  have h : ∀ (z : κ → ℂ) (s : ι), (∑ i, z i • lkVec F i).ofLp s = (F *ᵥ z) s := by
    intro z s
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show z i * F s i = F s i * z i
    exact mul_comm _ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun s => by rw [← hz, h]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext s
    exact (h z s).trans (hz s).symm

/-- Families in the span of the columns of `F` are `F Z`. -/
theorem lk_fam_span {ι κ μ : Type*} [Fintype ι] [Fintype κ] (F : Matrix ι κ ℂ)
    (u : μ → EuclideanSpace ℂ ι) (h : ∀ j, u j ∈ Submodule.span ℂ (Set.range (lkVec F))) :
    ∃ Z : Matrix κ μ ℂ, lkMat u = F * Z := by
  choose z hz using fun j => (lk_mem_span F (u j)).1 (h j)
  refine ⟨Matrix.of fun k j => z j k, ?_⟩
  ext s j
  rw [Matrix.mul_apply]
  exact hz j s

theorem lk_span_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (F : Matrix ι κ ℂ)
    (Z : Matrix κ μ ℂ) : Submodule.span ℂ (Set.range (lkVec (F * Z))) ≤
      Submodule.span ℂ (Set.range (lkVec F)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine (lk_mem_span F _).2 ⟨fun k => Z k j, fun s => ?_⟩
  show (F * Z) s j = _
  rw [Matrix.mul_apply]
  rfl

theorem lk_map_span {ι κ μ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ)
    (F : Matrix κ μ ℂ) : (Submodule.span ℂ (Set.range (lkVec F))).map (lkOp B) =
      Submodule.span ℂ (Set.range (lkVec (B * F))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem lk_quad_sum {ι : Type*} [Fintype ι] {m : ℕ} (B : Matrix ι ι ℂ)
    (u : Fin m → EuclideanSpace ℂ ι) :
    ∑ j, (inner ℂ (u j) (lkOp B (u j))).re = ((lkMat u)ᴴ * B * lkMat u).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := lk_inner_vec (lkMat u) (B * lkMat u) j j
  rw [← Matrix.mul_assoc] at h
  rw [Matrix.diag_apply, ← h]
  rfl

section Blocks

variable {p q : ℕ}

theorem lk_top_gram (U W : LkM 3 p) :
    (fromRows U (0 : LkM 3 p))ᴴ * fromRows W (0 : LkM 3 p) = Uᴴ * W := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, Matrix.mul_zero,
    add_zero]

theorem lk_low_gram (U W : LkM 3 p) :
    (fromRows (0 : LkM 3 p) U)ᴴ * fromRows (0 : LkM 3 p) W = Uᴴ * W := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, Matrix.mul_zero,
    zero_add]

theorem lk_top_mul (H K : LkM 3 3) (U : LkM 3 p) :
    fromBlocks H 0 0 K * fromRows U (0 : LkM 3 p) = fromRows (H * U) 0 := by
  rw [fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    add_zero]

theorem lk_low_mul (H K : LkM 3 3) (U : LkM 3 p) :
    fromBlocks H 0 0 K * fromRows (0 : LkM 3 p) U = fromRows 0 (K * U) := by
  rw [fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    zero_add]

theorem lk_down_mul (T : LkM 3 3) (U W : LkM 3 p) :
    (fromBlocks (0 : LkM 3 3) 0 T 0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromRows U W : Matrix (Fin 3 ⊕ Fin 3) (Fin p) ℂ) = fromRows 0 (T * U) := by
  simp only [fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero]

theorem lk_rows_mul (U W : LkM 3 p) (Z : LkM p q) :
    fromRows U W * Z = fromRows (U * Z) (W * Z) := fromRows_mul U W Z

theorem lk_rows_low {U W U' W' : LkM 3 p} (h : fromRows U W = fromRows U' W') : W = W' := by
  ext i j
  exact congrFun (congrFun h (Sum.inr i)) j

end Blocks

/-- **Transport.** One side `a` is produced; the other side may be any orthonormal frame `b` of the
image of the span of `a` under `diag t`. -/
theorem lk_transport (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (I : Finset (Fin 3)) (m : ℕ) (hI : I.card = m) :
    ∃ a : LkM 3 m, aᴴ * a = 1 ∧ ∀ b : LkM 3 m, bᴴ * b = 1 →
      (∃ R : LkM m m, lkD t * a = b * R) →
      ∑ i ∈ I, ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) ≤
        (aᴴ * H * a).trace.re - (bᴴ * K * b).trace.re := by
  subst hI
  obtain ⟨U, lam, hlam, hgH, hU1, hU2, hdH⟩ := sp_diag H hH
  obtain ⟨V, mu, hmu, hgK, hV1, hV2, hdK⟩ := sp_diag K hK
  have hUH : Uᴴ * (H * U) = lkD lam := by
    have h : Uᴴ * (U * lkD lam * Uᴴ * U) = (Uᴴ * U) * lkD lam * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    rw [hdH, h, hU1, Matrix.one_mul, Matrix.mul_one]
  have hVK : Vᴴ * (K * V) = lkD mu := by
    have h : Vᴴ * (V * lkD mu * Vᴴ * V) = (Vᴴ * V) * lkD mu * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [hdK, h, hV1, Matrix.one_mul, Matrix.mul_one]
  have hB : (fromBlocks H 0 0 K).IsHermitian := by
    show (fromBlocks H 0 0 K)ᴴ = _
    rw [fromBlocks_conjTranspose, hH.eq, hK.eq, conjTranspose_zero]
  have hF : Orthonormal ℂ (lkVec (fromRows U (0 : LkM 3 3))) :=
    (lk_orth _).2 ((lk_top_gram U U).trans hU1)
  have hG : Orthonormal ℂ (lkVec (fromRows (0 : LkM 3 3) V)) :=
    (lk_orth _).2 ((lk_low_gram V V).trans hV1)
  have hFA : ∀ i j, inner ℂ (lkVec (fromRows U (0 : LkM 3 3)) i)
      (lkOp (fromBlocks H 0 0 K) (lkVec (fromRows U (0 : LkM 3 3)) j)) =
      if i = j then (lam i : ℂ) else 0 := by
    intro i j
    rw [lkOp_vec, lk_inner_vec, lk_top_mul, lk_top_gram, hUH]
    exact diagonal_apply _ i j
  have hGA : ∀ i j, inner ℂ (lkVec (fromRows (0 : LkM 3 3) V) i)
      (lkOp (fromBlocks H 0 0 K) (lkVec (fromRows (0 : LkM 3 3) V) j)) =
      if i = j then (mu i : ℂ) else 0 := by
    intro i j
    rw [lkOp_vec, lk_inner_vec, lk_low_mul, lk_low_gram, hVK]
    exact diagonal_apply _ i j
  have hts : lkD (fun i => (t i)⁻¹) * lkD t = 1 := by
    rw [lkD_mul]
    exact lkD_one _ fun i => inv_mul_cancel₀ (ht i).ne'
  have hJ : (Submodule.span ℂ (Set.range (lkVec (fromRows U (0 : LkM 3 3))))).map
      (lkOp (fromBlocks (0 : LkM 3 3) 0 (lkD t) 0)) =
      Submodule.span ℂ (Set.range (lkVec (fromRows (0 : LkM 3 3) V))) := by
    rw [lk_map_span, lk_down_mul]
    apply le_antisymm
    · have h : fromRows (0 : LkM 3 3) (lkD t * U) =
          fromRows (0 : LkM 3 3) V * (Vᴴ * (lkD t * U)) := by
        rw [lk_rows_mul, Matrix.zero_mul, ← Matrix.mul_assoc V, hV2, Matrix.one_mul]
      rw [h]
      exact lk_span_mul _ _
    · have h : fromRows (0 : LkM 3 3) V = fromRows (0 : LkM 3 3) (lkD t * U) *
          (Uᴴ * (lkD (fun i => (t i)⁻¹) * V)) := by
        have hts' : lkD t * lkD (fun i => (t i)⁻¹) = 1 := by
          rw [lkD_mul]
          exact lkD_one _ fun i => mul_inv_cancel₀ (ht i).ne'
        rw [lk_rows_mul, Matrix.zero_mul, Matrix.mul_assoc (lkD t), ← Matrix.mul_assoc U, hU2,
          Matrix.one_mul, ← Matrix.mul_assoc, hts', Matrix.one_mul]
      rw [h]
      exact lk_span_mul _ _
  obtain ⟨u, w, hu, hw, huF, hspan, hsum⟩ := lemmaA_k3_proved (lkOp (fromBlocks H 0 0 K))
    (lkOp_symm _ hB) _ _ hF hG lam mu hlam hmu hFA hGA
    (lkOp (fromBlocks (0 : LkM 3 3) 0 (lkD t) 0)) hJ I
  obtain ⟨Z, hZ⟩ := lk_fam_span _ u huF
  have hu' : lkMat u = fromRows (U * Z) 0 := by
    rw [hZ, lk_rows_mul, Matrix.zero_mul]
  have hwS : ∀ j, w j ∈ Submodule.span ℂ (Set.range (lkVec
      ((fromBlocks (0 : LkM 3 3) 0 (lkD t) 0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
        (lkMat u : Matrix (Fin 3 ⊕ Fin 3) _ ℂ)))) := by
    intro j
    rw [← lk_map_span, lkVec_mat, hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨R1, hR1⟩ := lk_fam_span _ w hwS
  have hw' : lkMat w = fromRows 0 (lkD t * (U * Z) * R1) := by
    rw [hR1, hu', lk_down_mul, lk_rows_mul, Matrix.zero_mul]
  refine ⟨U * Z, ?_, ?_⟩
  · rw [← lk_top_gram, ← hu']
    exact (lk_orth _).1 hu
  · rintro b hb ⟨R, hR⟩
    have hbQ : lkD t * (U * Z) * R1 = b * (R * R1) := by rw [hR, Matrix.mul_assoc]
    have hQ1 : (R * R1)ᴴ * (R * R1) = 1 := by
      have h1 : (lkMat w)ᴴ * lkMat w = 1 := (lk_orth _).1 hw
      have h2 : (b * (R * R1))ᴴ * (b * (R * R1)) = (R * R1)ᴴ * ((bᴴ * b) * (R * R1)) := by
        rw [conjTranspose_mul b]
        simp only [Matrix.mul_assoc]
      rw [hw', lk_low_gram, hbQ, h2, hb, Matrix.one_mul] at h1
      exact h1
    have hQ2 : (R * R1) * (R * R1)ᴴ = 1 := mul_eq_one_comm.1 hQ1
    have hta : ((lkMat u)ᴴ * fromBlocks H 0 0 K * lkMat u).trace =
        ((U * Z)ᴴ * H * (U * Z)).trace := by
      rw [Matrix.mul_assoc, hu', lk_top_mul, lk_top_gram, ← Matrix.mul_assoc]
    have htb : ((lkMat w)ᴴ * fromBlocks H 0 0 K * lkMat w).trace = (bᴴ * K * b).trace := by
      rw [Matrix.mul_assoc, hw', lk_low_mul, lk_low_gram, hbQ]
      have h3 : (b * (R * R1))ᴴ * (K * (b * (R * R1))) =
          (R * R1)ᴴ * (bᴴ * K * b * (R * R1)) := by
        rw [conjTranspose_mul b]
        simp only [Matrix.mul_assoc]
      rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc _ (R * R1), hQ2, Matrix.mul_one]
    have hs : ∑ i ∈ I, ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) =
        ∑ i ∈ I, (lam i - mu i) :=
      Finset.sum_congr rfl fun i _ => by rw [hgH i, hgK i]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, lk_quad_sum, lk_quad_sum, hta, htb] at hsum
    rw [hs, Finset.sum_sub_distrib]
    exact hsum

/-- Transport for one index, with vectors. -/
theorem lk_transport_one (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (i : Fin 3) :
    ∃ a : Fin 3 → ℂ, lkN a = 1 ∧ ∀ (b : Fin 3 → ℂ) (r : ℝ), lkN b = 1 →
      lkD t *ᵥ a = (r : ℂ) • b →
      (eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0 ≤
        lkR a (H *ᵥ a) - lkR b (K *ᵥ b) := by
  obtain ⟨a, ha, h⟩ := lk_transport H K hH hK t ht {i} 1 (Finset.card_singleton i)
  have htr : ∀ (B : LkM 3 3) (x : LkM 3 1),
      (xᴴ * B * x).trace.re = lkR (fun s => x s 0) (B *ᵥ fun s => x s 0) := by
    intro B x
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  refine ⟨fun s => a s 0, ?_, ?_⟩
  · rw [lk_col, ha, Matrix.one_apply_eq, Complex.one_re]
  · intro b r hb hab
    have hb1 : (Matrix.of fun (s : Fin 3) (_ : Fin 1) => b s)ᴴ *
        (Matrix.of fun (s : Fin 3) (_ : Fin 1) => b s) = 1 := by
      ext x y
      have hx : x = 0 := Subsingleton.elim _ _
      have hy : y = 0 := Subsingleton.elim _ _
      subst hx
      subst hy
      rw [Matrix.one_apply_eq, Matrix.mul_apply]
      have h1 : ∀ s, star (b s) * b s = ((‖b s‖ ^ 2 : ℝ) : ℂ) := fun s => sp_star_mul (b s)
      have h2 : (∑ s, ‖b s‖ ^ 2 : ℝ) = 1 := by
        rw [← sp_norm_dot]
        exact hb
      have h3 : ∑ s, star (b s) * b s = (1 : ℂ) := by
        rw [Finset.sum_congr rfl fun s _ => h1 s, ← Complex.ofReal_sum, h2, Complex.ofReal_one]
      exact h3
    have h4 := h _ hb1 ⟨Matrix.of fun _ _ => (r : ℂ), by
      ext s x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      have h5 := congrFun hab s
      rw [mulVec_diagonal] at h5
      rw [diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one]
      exact h5.trans (mul_comm _ _)⟩
    rw [Finset.sum_singleton, htr, htr] at h4
    exact h4


/-! ## 7. Counting for differences of two Gram matrices -/

/-- **Counting.** If `w = P (up s) + Q (um s)` satisfies `|w|² ≤ sig (|up s|² - |um s|²)` on a space
of dimension at least `m - e`, then eigenvalue number `e` of `P P* - Q Q*` is at most `sig`. -/
theorem lk_count {d m : ℕ} {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    (P Q : LkM d m) (hD : (P * Pᴴ - Q * Qᴴ).IsHermitian) (sig : ℝ) (hsig : 0 ≤ sig)
    (up um : S →ₗ[ℂ] (Fin m → ℂ)) (hinj : ∀ s, up s = 0 → um s = 0 → s = 0)
    (hw : ∀ s, lkN (P *ᵥ up s + Q *ᵥ um s) ≤ sig * (lkN (up s) - lkN (um s)))
    (hle : ∀ s, lkN (um s) ≤ lkN (up s)) (e : ℕ) (he : e < d)
    (hS : m ≤ e + Module.finrank ℂ S) : (eigs _ hD).getD e 0 ≤ sig := by
  refine sp_getD_le_of_count _ hD sig e he fun Z hZ => ?_
  by_contra hlt
  have hcard : Fintype.card (Fin m) < Module.finrank ℂ (Z × S) := by
    rw [Module.finrank_prod, Fintype.card_fin]
    omega
  obtain ⟨⟨z, s⟩, hx0, hx⟩ := sp_exists_ne_zero (E := Z × S) (fun j : Fin m =>
    (lkCo Pᴴ j ∘ₗ Z.subtype ∘ₗ LinearMap.fst ℂ Z S) -
      (LinearMap.proj j ∘ₗ up ∘ₗ LinearMap.snd ℂ Z S)) hcard
  have hzs : Pᴴ *ᵥ (z : Fin d → ℂ) = up s := funext fun j => sub_eq_zero.1 (hx j)
  by_cases hz : (z : Fin d → ℂ) = 0
  · have h1 : up s = 0 := by rw [← hzs, hz, mulVec_zero]
    have h2 : um s = 0 := by
      apply lkN_eq_zero
      have h3 := hle s
      rw [h1, lkN_zero] at h3
      exact h3
    refine hx0 (Prod.ext (Subtype.ext hz) (hinj s h1 h2))
  · have hform := hZ z z.2 hz
    have hf1 : (star (z : Fin d → ℂ) ⬝ᵥ ((P * Pᴴ - Q * Qᴴ) *ᵥ (z : Fin d → ℂ))).re =
        lkN (up s) - lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) := by
      show lkR (z : Fin d → ℂ) ((P * Pᴴ - Q * Qᴴ) *ᵥ (z : Fin d → ℂ)) = _
      rw [sub_mulVec, lkR_sub, lk_gram, lk_gram, hzs]
    rw [hf1] at hform
    have hform' : sig * lkN (z : Fin d → ℂ) < lkN (up s) - lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) := hform
    have h2 := lkN_nonneg ((P *ᵥ up s + Q *ᵥ um s) - (sig : ℂ) • (z : Fin d → ℂ))
    have h3 : lkR (P *ᵥ up s + Q *ᵥ um s) (z : Fin d → ℂ) =
        lkN (up s) + lkR (Qᴴ *ᵥ (z : Fin d → ℂ)) (um s) := by
      rw [lkR_comm, lkR_add, lkR_mulVec, lkR_mulVec, hzs]
      rfl
    rw [lkN_sub, lkR_smul, lkN_smul, h3] at h2
    have h4 := lkN_nonneg (Qᴴ *ᵥ (z : Fin d → ℂ) + um s)
    rw [lkN_add] at h4
    have h1 := hw s
    have h5 := hle s
    generalize lkN (P *ᵥ up s + Q *ᵥ um s) = W at h1 h2
    generalize lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) = y at hform' h4
    generalize lkR (Qᴴ *ᵥ (z : Fin d → ℂ)) (um s) = r at h2 h4
    generalize lkN (z : Fin d → ℂ) = N at hform' h2
    have hk : ∀ w, lkN w = 0 → ∀ v : Fin d → ℂ, lkR w v = 0 := by
      intro w hw0 v
      rw [lkN_eq_zero w hw0.le, lkR_comm, ← sub_self (0 : Fin d → ℂ), lkR_sub, sub_self]
    rcases hsig.eq_or_lt with h0 | hpos
    · have h6 : lkN (P *ᵥ up s + Q *ᵥ um s) = 0 := by
        refine le_antisymm ?_ (lkN_nonneg _)
        have h7 := hw s
        rw [← h0, zero_mul] at h7
        exact h7
      rw [hk _ h6 z] at h3
      rw [← h0, zero_mul] at hform'
      have h8 := lkN_nonneg (Qᴴ *ᵥ (z : Fin d → ℂ) + um s)
      rw [lkN_add] at h8
      have h9 : 0 < lkN (up s) - lkN (Qᴴ *ᵥ (z : Fin d → ℂ)) := by
        rw [← h0, zero_mul] at hform
        exact hform
      linarith
    · have h6 := mul_lt_mul_of_pos_left hform' hpos
      have h7 := mul_nonneg hpos.le h4
      nlinarith

/-- `|P p + Q q|²` when `P* Q` is diagonal. -/
theorem lk_two_norm {d m : ℕ} (P Q : LkM d m) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (C : Fin m → ℝ) (h : Pᴴ * Q = lkD C) (p q : Fin m → ℂ) :
    lkN (P *ᵥ p + Q *ᵥ q) = ∑ i, ((p i).re ^ 2 + (p i).im ^ 2 +
      2 * C i * ((p i).re * (q i).re + (p i).im * (q i).im) + ((q i).re ^ 2 + (q i).im ^ 2)) := by
  have h1 : lkR (P *ᵥ p) (Q *ᵥ q) =
      ∑ i, C i * ((p i).re * (q i).re + (p i).im * (q i).im) := by
    rw [lkR_comm, lkR_mulVec, mulVec_mulVec, h, lkR_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  rw [lkN_add, lk_iso P hP, lk_iso Q hQ, h1, lkN_sum, lkN_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The weight `kap = c / (1 + sig)` for `c² + sig² = 1`. -/
theorem lk_kappa (c sig : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ sig) (h : c ^ 2 + sig ^ 2 = 1) :
    ∃ k : ℝ, 0 ≤ k ∧ k * c = 1 - sig ∧ k ^ 2 * (1 + sig) = 1 - sig ∧ c * (1 + k ^ 2) = 2 * k := by
  have h1 : (0 : ℝ) < 1 + sig := by linarith
  have h2 : (c / (1 + sig)) * (1 + sig) = c := div_mul_cancel₀ c h1.ne'
  generalize hk : c / (1 + sig) = k at h2
  have hk0 : 0 ≤ k := by
    rw [← hk]
    exact div_nonneg hc h1.le
  have h3 : k * c = 1 - sig := by
    apply mul_right_cancel₀ h1.ne'
    linear_combination c * h2 + h
  have h4 : k ^ 2 * (1 + sig) = 1 - sig := by linear_combination k * h2 + h3
  refine ⟨k, hk0, h3, h4, ?_⟩
  linear_combination (-(1 + k ^ 2)) * h2 + k * h4

theorem lk_sqrt_sq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith)]
  ring

theorem lk_gram_diff_herm {d m : ℕ} (P Q : LkM d m) : (P * Pᴴ - Q * Qᴴ).IsHermitian :=
  (isHermitian_mul_conjTranspose_self P).sub (isHermitian_mul_conjTranspose_self Q)

/-- Two frames with `P* Q = diag C`: eigenvalue number `e` of the difference of projections. -/
theorem lk_same {d m : ℕ} (P Q : LkM d m) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (C : Fin m → ℝ) (h : Pᴴ * Q = lkD C) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (e : ℕ) (he : e < m)
    (hC : ∀ i : Fin m, e ≤ (i : ℕ) → c ≤ C i) :
    (eigs _ (lk_gram_diff_herm P Q)).getD e 0 ≤ Real.sqrt (1 - c ^ 2) := by
  have hs := Real.sqrt_nonneg (1 - c ^ 2)
  have hcs := lk_sqrt_sq c hc hc1
  generalize Real.sqrt (1 - c ^ 2) = sig at hs hcs ⊢
  obtain ⟨k, hk0, hk1, hk2, hk3⟩ := lk_kappa c sig hc hs hcs
  have hkle : k ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg k) hs]
  have hdim := lk_ker_dim (fun j : Fin e =>
    (LinearMap.proj (⟨j, j.2.trans he⟩ : Fin m) : (Fin m → ℂ) →ₗ[ℂ] ℂ))
  rw [Module.finrank_fin_fun, Fintype.card_fin] at hdim
  generalize hKdef : LinearMap.ker (LinearMap.pi fun j : Fin e =>
    (LinearMap.proj (⟨j, j.2.trans he⟩ : Fin m) : (Fin m → ℂ) →ₗ[ℂ] ℂ)) = K at hdim
  have hK : ∀ s ∈ K, ∀ i : Fin m, (i : ℕ) < e → s i = 0 := by
    intro s hsK i hi
    rw [← hKdef] at hsK
    exact congrFun (LinearMap.mem_ker.1 hsK) (⟨i, hi⟩ : Fin e)
  have hum : ∀ s : K, lkN ((((-k : ℝ) : ℂ) • K.subtype) s) = k ^ 2 * lkN (s : Fin m → ℂ) := by
    intro s
    show lkN (((-k : ℝ) : ℂ) • (s : Fin m → ℂ)) = _
    rw [lkN_smul, neg_sq]
  refine lk_count P Q _ sig hs K.subtype (((-k : ℝ) : ℂ) • K.subtype)
    (fun s h1 _ => Subtype.ext h1) (fun s => ?_) (fun s => ?_) e
    (he.trans_le (sp_isometry_le P hP)) hdim
  · rw [hum]
    show lkN (P *ᵥ (s : Fin m → ℂ) + Q *ᵥ (((-k : ℝ) : ℂ) • (s : Fin m → ℂ))) ≤
      sig * (lkN (s : Fin m → ℂ) - k ^ 2 * lkN (s : Fin m → ℂ))
    rw [lk_two_norm P Q hP hQ C h, show sig * (lkN (s : Fin m → ℂ) - k ^ 2 *
      lkN (s : Fin m → ℂ)) = (sig * (1 - k ^ 2)) * lkN (s : Fin m → ℂ) by ring, lkN_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases lt_or_ge (i : ℕ) e with hi | hi
    · rw [hK s s.2 i hi, Complex.zero_re, Complex.zero_im]
      norm_num
    · have h1 := hC i hi
      have h2 : 0 ≤ ((s : Fin m → ℂ) i).re ^ 2 + ((s : Fin m → ℂ) i).im ^ 2 := by positivity
      generalize ((s : Fin m → ℂ) i).re = x at h2
      generalize ((s : Fin m → ℂ) i).im = y at h2
      have h3 : 0 ≤ (x ^ 2 + y ^ 2) * (k * (C i - c)) :=
        mul_nonneg h2 (mul_nonneg hk0 (sub_nonneg.2 h1))
      have h4 : sig * (1 - k ^ 2) * (x ^ 2 + y ^ 2) -
          (x ^ 2 + y ^ 2 + 2 * C i * (x * (-k * x) + y * (-k * y)) +
            ((-k * x) ^ 2 + (-k * y) ^ 2)) = 2 * ((x ^ 2 + y ^ 2) * (k * (C i - c))) := by
        linear_combination (x ^ 2 + y ^ 2) * (2 * hk1 - hk2)
      linarith
  · rw [hum]
    show k ^ 2 * lkN (s : Fin m → ℂ) ≤ lkN (s : Fin m → ℂ)
    nlinarith [lkN_nonneg (s : Fin m → ℂ)]

/-- The scalar identity behind the mixed case. -/
theorem lk_scal (u1 u2 v1 v2 T C c sig k : ℝ) (k1 : k * c = 1 - sig)
    (k2 : k ^ 2 * (1 + sig) = 1 - sig) (k3 : c * (1 + k ^ 2) = 2 * k)
    (h : 2 * C * T = c * (1 + T ^ 2) ∨ (u1 = k * v1 ∧ u2 = k * v2)) :
    (u1 - k * v1) ^ 2 + (u2 - k * v2) ^ 2 +
      2 * C * ((u1 - k * v1) * (T * (v1 - k * u1)) + (u2 - k * v2) * (T * (v2 - k * u2))) +
      ((T * (v1 - k * u1)) ^ 2 + (T * (v2 - k * u2)) ^ 2) =
    sig * ((u1 ^ 2 + u2 ^ 2) * (1 - k ^ 2 * T ^ 2) + (v1 ^ 2 + v2 ^ 2) * (T ^ 2 - k ^ 2)) := by
  rcases h with h | ⟨h1, h2⟩
  · linear_combination ((u1 - k * v1) * (v1 - k * u1) + (u2 - k * v2) * (v2 - k * u2)) * h +
      (1 + T ^ 2) * (u1 * v1 + u2 * v2) * k3 -
      (1 + T ^ 2) * (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2) * k1 +
      ((u1 ^ 2 + u2 ^ 2) * T ^ 2 + (v1 ^ 2 + v2 ^ 2)) * k2
  · subst h1
    subst h2
    linear_combination (-(T ^ 2 * (v1 ^ 2 + v2 ^ 2) * (1 - k ^ 2))) * k2

/-- The degenerate level `sig = 0` of the same estimate. -/
theorem lk_scal_zero (u1 u2 v1 v2 T C c k : ℝ) (hC : C ≤ 1) (hT : 0 ≤ T) (hc : 0 ≤ c)
    (k1 : k * c = 1) (k2 : k ^ 2 = 1) (h : 2 * C * T = c * (1 + T ^ 2) ∨ (u1 = k * v1 ∧ u2 = k * v2)) :
    0 ≤ (u1 ^ 2 + u2 ^ 2) * (1 - k ^ 2 * T ^ 2) + (v1 ^ 2 + v2 ^ 2) * (T ^ 2 - k ^ 2) := by
  have hc2 : c ^ 2 = 1 := by
    have h1 : (k * c) ^ 2 = 1 := by rw [k1, one_pow]
    rw [mul_pow, k2, one_mul] at h1
    exact h1
  have hc1 : c = 1 := by
    have h1 : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith
  rcases h with h | ⟨h1, h2⟩
  · have hT1 : (T - 1) ^ 2 ≤ 0 := by
      rw [hc1] at h
      nlinarith [mul_nonneg hT (sub_nonneg.2 hC)]
    have hT2 : T - 1 = 0 := by
      have h3 : (T - 1) ^ 2 = 0 := le_antisymm hT1 (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).1 h3
    have hT3 : T = 1 := by linarith
    rw [hT3, k2]
    norm_num
  · refine le_of_eq ?_
    rw [h1, h2]
    linear_combination (T ^ 2 * (v1 ^ 2 + v2 ^ 2) * (1 + k ^ 2)) * k2

/-- A matrix with two given columns. -/
def lkTwo {d : ℕ} (u w : Fin d → ℂ) : LkM d 2 := Matrix.of fun i => ![u i, w i]

theorem lkTwo_mulVec {d : ℕ} (u w : Fin d → ℂ) (v : Fin 2 → ℂ) :
    lkTwo u w *ᵥ v = v 0 • u + v 1 • w := by
  funext i
  show ∑ j, lkTwo u w i j * v j = v 0 * u i + v 1 * w i
  rw [Fin.sum_univ_two]
  show u i * v 0 + w i * v 1 = _
  ring

theorem lkTwo_gram {d : ℕ} (u w : Fin d → ℂ) :
    lkTwo u w * (lkTwo u w)ᴴ = lkTwo w u * (lkTwo w u)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_comm _ _

theorem lkTwo_trace {d : ℕ} (A : LkM d d) (u w : Fin d → ℂ) :
    ((lkTwo u w)ᴴ * A * lkTwo u w).trace.re = lkR u (A *ᵥ u) + lkR w (A *ᵥ w) := by
  rw [Matrix.trace, Fin.sum_univ_two, Complex.add_re, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- **Mixed case, one level.** `P = [X a, Y b']`, `Q = [Y a', X b]`, where `a'`, `b'` are the
normalised images of `a`, `b` under `diag T`. -/
theorem lk_mixed {d : ℕ} (X Y : LkM d 2) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (C : Fin 2 → ℝ)
    (hXY : Xᴴ * Y = lkD C) (hC1 : ∀ i, C i ≤ 1) (T : Fin 2 → ℝ) (hT : ∀ i, 0 ≤ T i)
    (a b a' b' : Fin 2 → ℂ) (ha : lkN a = 1) (hb : lkN b = 1) (ha' : lkN a' = 1)
    (hb' : lkN b' = 1) (ma mb : ℝ) (hmb0 : mb ≠ 0) (hma : (ma : ℂ) • a' = lkD T *ᵥ a)
    (hmb : (mb : ℂ) • b' = lkD T *ᵥ b) (c sig k : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ sig)
    (k1 : k * c = 1 - sig) (k2 : k ^ 2 * (1 + sig) = 1 - sig) (k3 : c * (1 + k ^ 2) = 2 * k)
    (S : Submodule ℂ (Fin 2 → ℂ)) (e : ℕ) (he : e < d) (hS : 2 ≤ e + Module.finrank ℂ S)
    (hcond : ∀ s ∈ S, ∀ i, 2 * C i * T i = c * (1 + T i ^ 2) ∨
      s 0 * a i = (k : ℂ) * (s 1 * b i)) :
    (eigs _ (lk_gram_diff_herm (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)))).getD e 0 ≤
      sig := by
  have hma2 : ma ^ 2 = ∑ i, T i ^ 2 * ((a i).re ^ 2 + (a i).im ^ 2) := by
    have h1 := congrArg lkN hma
    rw [lkN_smul, ha', mul_one, lkN_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hmb2 : mb ^ 2 = ∑ i, T i ^ 2 * ((b i).re ^ 2 + (b i).im ^ 2) := by
    have h1 := congrArg lkN hmb
    rw [lkN_smul, hb', mul_one, lkN_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  obtain ⟨up, hup⟩ : ∃ up : S →ₗ[ℂ] (Fin 2 → ℂ), ∀ s : S, up s 0 = (s : Fin 2 → ℂ) 0 ∧
      up s 1 = (mb : ℂ) * (s : Fin 2 → ℂ) 1 := by
    refine ⟨(lkD ![1, mb]).mulVecLin ∘ₗ S.subtype, fun s => ⟨?_, ?_⟩⟩
    · show (lkD ![1, mb] *ᵥ (s : Fin 2 → ℂ)) 0 = _
      rw [mulVec_diagonal]
      show ((1 : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_one, one_mul]
    · show (lkD ![1, mb] *ᵥ (s : Fin 2 → ℂ)) 1 = _
      rw [mulVec_diagonal]
      rfl
  obtain ⟨um, hum⟩ : ∃ um : S →ₗ[ℂ] (Fin 2 → ℂ), ∀ s : S,
      um s 0 = ((-(k * ma) : ℝ) : ℂ) * (s : Fin 2 → ℂ) 0 ∧
      um s 1 = ((-k : ℝ) : ℂ) * (s : Fin 2 → ℂ) 1 := by
    refine ⟨(lkD ![-(k * ma), -k]).mulVecLin ∘ₗ S.subtype, fun s => ⟨?_, ?_⟩⟩
    · show (lkD ![-(k * ma), -k] *ᵥ (s : Fin 2 → ℂ)) 0 = _
      rw [mulVec_diagonal]
      rfl
    · show (lkD ![-(k * ma), -k] *ᵥ (s : Fin 2 → ℂ)) 1 = _
      rw [mulVec_diagonal]
      rfl
  -- `w` in the coordinates of the two frames
  have hw : ∀ s : S, lkTwo (X *ᵥ a) (Y *ᵥ b') *ᵥ up s + lkTwo (Y *ᵥ a') (X *ᵥ b) *ᵥ um s =
      X *ᵥ (fun i => (s : Fin 2 → ℂ) 0 * a i - (k : ℂ) * ((s : Fin 2 → ℂ) 1 * b i)) +
      Y *ᵥ (fun i => (T i : ℂ) * ((s : Fin 2 → ℂ) 1 * b i - (k : ℂ) *
        ((s : Fin 2 → ℂ) 0 * a i))) := by
    intro s
    have hp : (fun i => (s : Fin 2 → ℂ) 0 * a i - (k : ℂ) * ((s : Fin 2 → ℂ) 1 * b i)) =
        ((s : Fin 2 → ℂ) 0) • a + (((-k : ℝ) : ℂ) * (s : Fin 2 → ℂ) 1) • b := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_neg]
      ring
    have hq : (fun i => (T i : ℂ) * ((s : Fin 2 → ℂ) 1 * b i - (k : ℂ) *
        ((s : Fin 2 → ℂ) 0 * a i))) = ((mb : ℂ) * (s : Fin 2 → ℂ) 1) • b' +
        (((-(k * ma) : ℝ) : ℂ) * (s : Fin 2 → ℂ) 0) • a' := by
      funext i
      have h1 : (ma : ℂ) * a' i = (T i : ℂ) * a i := by
        have h := congrFun hma i
        rw [mulVec_diagonal] at h
        exact h
      have h2 : (mb : ℂ) * b' i = (T i : ℂ) * b i := by
        have h := congrFun hmb i
        rw [mulVec_diagonal] at h
        exact h
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_mul]
      linear_combination (k : ℂ) * (s : Fin 2 → ℂ) 0 * h1 - (s : Fin 2 → ℂ) 1 * h2
    rw [hp, hq, lkTwo_mulVec, lkTwo_mulVec, (hup s).1, (hup s).2, (hum s).1, (hum s).2,
      mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul]
    abel
  have hdiff : ∀ s : S, lkN (up s) - lkN (um s) =
      ∑ i, ((((s : Fin 2 → ℂ) 0 * a i).re ^ 2 + ((s : Fin 2 → ℂ) 0 * a i).im ^ 2) *
        (1 - k ^ 2 * T i ^ 2) + (((s : Fin 2 → ℂ) 1 * b i).re ^ 2 +
        ((s : Fin 2 → ℂ) 1 * b i).im ^ 2) * (T i ^ 2 - k ^ 2)) := by
    intro s
    rw [lkN_sum, Fin.sum_univ_two] at ha hb
    rw [Fin.sum_univ_two] at hma2 hmb2
    rw [lkN_sum, lkN_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, (hup s).1,
      (hup s).2, (hum s).1, (hum s).2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    generalize ((s : Fin 2 → ℂ) 0).re = x0
    generalize ((s : Fin 2 → ℂ) 0).im = y0
    generalize ((s : Fin 2 → ℂ) 1).re = x1
    generalize ((s : Fin 2 → ℂ) 1).im = y1
    linear_combination (-(x0 ^ 2 + y0 ^ 2)) * ha + k ^ 2 * (x1 ^ 2 + y1 ^ 2) * hb -
      k ^ 2 * (x0 ^ 2 + y0 ^ 2) * hma2 + (x1 ^ 2 + y1 ^ 2) * hmb2
  have hcond' : ∀ s : S, ∀ i, 2 * C i * T i = c * (1 + T i ^ 2) ∨
      (((s : Fin 2 → ℂ) 0 * a i).re = k * ((s : Fin 2 → ℂ) 1 * b i).re ∧
        ((s : Fin 2 → ℂ) 0 * a i).im = k * ((s : Fin 2 → ℂ) 1 * b i).im) := by
    intro s i
    refine (hcond s s.2 i).imp id fun h => ?_
    rw [h, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨rfl, rfl⟩
  have hest : ∀ s : S, lkN (lkTwo (X *ᵥ a) (Y *ᵥ b') *ᵥ up s +
      lkTwo (Y *ᵥ a') (X *ᵥ b) *ᵥ um s) = sig * (lkN (up s) - lkN (um s)) := by
    intro s
    rw [hw s, lk_two_norm X Y hX hY C hXY, hdiff s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact lk_scal _ _ _ _ (T i) (C i) c sig k k1 k2 k3 (hcond' s i)
  refine lk_count _ _ _ sig hs up um ?_ (fun s => (hest s).le) (fun s => ?_) e he hS
  · intro s h1 _
    have h2 : (s : Fin 2 → ℂ) 0 = 0 := by
      rw [← (hup s).1, h1]
      rfl
    have h3 : (mb : ℂ) * (s : Fin 2 → ℂ) 1 = 0 := by
      rw [← (hup s).2, h1]
      rfl
    have h4 : (s : Fin 2 → ℂ) 1 = 0 :=
      (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 hmb0)
    refine Subtype.ext (funext ?_)
    exact Fin.forall_fin_two.2 ⟨h2, h4⟩
  · rcases hs.eq_or_lt with h0 | hpos
    · have h1 : 0 ≤ lkN (up s) - lkN (um s) := by
        rw [hdiff s]
        rw [← h0, sub_zero] at k1
        rw [← h0, sub_zero, add_zero, mul_one] at k2
        exact Finset.sum_nonneg fun i _ =>
          lk_scal_zero _ _ _ _ (T i) (C i) c k (hC1 i) (hT i) hc k1 k2 (hcond' s i)
      linarith
    · have h1 := hest s
      have h2 : 0 ≤ sig * (lkN (up s) - lkN (um s)) := by
        rw [← h1]
        exact lkN_nonneg _
      have h3 := (mul_nonneg_iff_of_pos_left hpos).1 h2
      linarith

/-! ## 8. Lemma T for differences of Gram matrices -/

theorem lk_rank_le {d m : ℕ} (P Q : LkM d m) (hD : (P * Pᴴ - Q * Qᴴ).IsHermitian) (j : ℕ)
    (hmj : m ≤ j) (hj : j < d) : (eigs _ hD).getD j 0 ≤ 0 := by
  refine lk_top_le _ hD (fun a : Fin m => lkCo Pᴴ a) 0 j hj (by rw [Fintype.card_fin]; exact hmj) ?_
  intro v hv
  have h0 : Pᴴ *ᵥ v = 0 := funext fun a => hv a
  rw [sub_mulVec, lkR_sub, lk_gram, lk_gram, h0, lkN_zero, zero_mul]
  linarith [lkN_nonneg (Qᴴ *ᵥ v)]

theorem lk_traceT {d m : ℕ} (A : LkM d d) (hA : A.IsHermitian) (P Q : LkM d m) (h2 : 2 * m ≤ d)
    (htr : (Pᴴ * P).trace = (Qᴴ * Q).trace) (tau : ℕ → ℝ) (htau : Antitone tau)
    (htau0 : ∀ j, 0 ≤ tau j)
    (h1 : ∀ e, e < m → (eigs _ (lk_gram_diff_herm P Q)).getD e 0 ≤ tau e)
    (h1' : ∀ e, e < m → (eigs _ (lk_gram_diff_herm Q P)).getD e 0 ≤ tau e) :
    (Pᴴ * A * P).trace.re - (Qᴴ * A * Q).trace.re ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * tau j := by
  have hD := lk_gram_diff_herm P Q
  have hcyc : ∀ R : LkM d m, (A * (R * Rᴴ)).trace = (Rᴴ * A * R).trace := by
    intro R
    rw [Matrix.trace_mul_comm A, Matrix.trace_mul_cycle Rᴴ A R]
  have hneg : ∀ j, j < d → (eigs _ (lk_gram_diff_herm Q P)).getD j 0 =
      -(eigs _ hD).getD (d - 1 - j) 0 := by
    intro j hj
    rw [← lk_eigs_neg _ hD hD.neg j hj]
    exact congrArg (fun L => L.getD j 0) (lk_eigs_congr (neg_sub _ _).symm _ _)
  have h := lemmaT_proved A (P * Pᴴ - Q * Qᴴ) hA hD m h2 tau htau htau0
    (by rw [Matrix.trace_sub, Matrix.trace_mul_comm P, Matrix.trace_mul_comm Q, htr, sub_self])
    (fun j hj => h1 j hj)
    (fun j hj => by
      have h3 := h1' j hj
      rw [hneg j (by omega)] at h3
      linarith)
    (fun j hj hjd => lk_rank_le P Q hD j hj hjd)
    (fun j hj hjd => by
      have h3 := lk_rank_le Q P (lk_gram_diff_herm Q P) j hj hjd
      rw [hneg j hjd] at h3
      linarith)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcyc, hcyc] at h
  exact h


/-! ## 9. The frame produced by `diag t` -/

/-- Singular values of `diag t` on an isometry. -/
theorem lk_frame (t : Fin 3 → ℝ) (ht : Monotone t) (ht1 : ∀ i, 1 ≤ t i) {m : ℕ} (P : LkM 3 m)
    (hP : Pᴴ * P = 1) : ∃ (V : LkM m m) (r : Fin m → ℝ) (B : LkM 3 m),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Bᴴ * B = 1 ∧ lkD t * (P * V) = B * lkD r ∧ (∀ j, 1 ≤ r j) ∧
      ∀ (j : Fin m) (h : (j : ℕ) < 3), t ⟨j, h⟩ ≤ r j := by
  have hm3 := sp_isometry_le P hP
  have hT : (lkD fun i => t i ^ 2).IsHermitian := lkD_herm _
  have hG : (Pᴴ * (lkD fun i => t i ^ 2) * P).IsHermitian := isHermitian_conjTranspose_mul_mul P hT
  obtain ⟨V, lam, -, hg, hV1, hV2, hd⟩ := sp_diag _ hG.neg
  have ht0 : ∀ i, 0 ≤ t i := fun i => zero_le_one.trans (ht1 i)
  have hlow : ∀ (j : Fin m) (h : (j : ℕ) < 3), t ⟨j, h⟩ ^ 2 ≤ -lam j := by
    intro j h
    have h1 := (sp_interlacing _ hT P hP hG).2 ((j : ℕ) + 1) (by omega) j.2
    have h2 := lk_eigs_diag_mono (fun i => t i ^ 2)
      (fun a b hab => pow_le_pow_left₀ (ht0 a) (ht hab) 2) hT (Fin.rev ⟨j, h⟩)
    rw [Fin.rev_rev, Fin.val_rev] at h2
    have h3 := lk_eigs_neg _ hG hG.neg (j : ℕ) j.2
    rw [hg j, show m - 1 - (j : ℕ) = m - ((j : ℕ) + 1) by omega] at h3
    have h4 : (eigs (lkD fun i => t i ^ 2) hT).getD (3 - ((j : ℕ) + 1)) 0 = t ⟨j, h⟩ ^ 2 := h2
    rw [h4] at h1
    linarith
  have hone : ∀ j, 1 ≤ -lam j := by
    intro j
    have h1 := hlow j (j.2.trans_le hm3)
    have h2 := ht1 ⟨j, j.2.trans_le hm3⟩
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r : Fin m → ℝ, ∀ j, r j = Real.sqrt (-lam j) := ⟨_, fun j => rfl⟩
  have hr2 : ∀ j, r j ^ 2 = -lam j := fun j => by
    rw [hr j, Real.sq_sqrt (zero_le_one.trans (hone j))]
  have hr1 : ∀ j, 1 ≤ r j := fun j => by
    rw [hr j]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact hone j)
  have hgram : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) = lkD fun j => r j ^ 2 := by
    have h1 : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) =
        -(Vᴴ * (-(Pᴴ * (lkD t * lkD t) * P)) * V) := by
      rw [conjTranspose_mul (lkD t), conjTranspose_mul P, lkD_star, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg]
      simp only [Matrix.mul_assoc]
    have h2 : lkD t * lkD t = lkD fun i => t i ^ 2 := by
      rw [lkD_mul]
      exact congrArg lkD (funext fun i => (sq (t i)).symm)
    have h3 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hd, h3, hV1, Matrix.one_mul, Matrix.mul_one, ← lkD_neg]
    exact congrArg lkD (funext fun j => (hr2 j).symm)
  have hrne : ∀ j, r j ≠ 0 := fun j => (zero_lt_one.trans_le (hr1 j)).ne'
  refine ⟨V, r, lkD t * (P * V) * lkD fun j => (r j)⁻¹, hV1, hV2, ?_, ?_, hr1, ?_⟩
  · have h1 : (lkD t * (P * V) * lkD fun j => (r j)⁻¹)ᴴ *
        (lkD t * (P * V) * lkD fun j => (r j)⁻¹) =
        (lkD fun j => (r j)⁻¹) * ((lkD t * (P * V))ᴴ * (lkD t * (P * V))) *
          lkD fun j => (r j)⁻¹ := by
      rw [conjTranspose_mul (lkD t * (P * V)), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hgram, lkD_mul, lkD_mul]
    refine lkD_one _ fun j => ?_
    have h2 := hrne j
    field_simp
  · rw [Matrix.mul_assoc _ (lkD fun j => (r j)⁻¹), lkD_mul,
      lkD_one _ fun j => inv_mul_cancel₀ (hrne j), Matrix.mul_one]
  · intro j h
    rw [hr j]
    exact Real.le_sqrt_of_sq_le (hlow j h)

/-- The multipliers `t_i = (c_i + √(c_i² - c_0²)) / c_0`. -/
theorem lk_mult (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0) :
    ∃ t : Fin 3 → ℝ, Monotone t ∧ (∀ i, 1 ≤ t i) ∧
      ∀ i, 2 * c i * t i = c 0 * (1 + t i ^ 2) := by
  have hle : ∀ i, c 0 ≤ c i := fun i => hc (Fin.zero_le i)
  have hnn : ∀ i, 0 ≤ c i ^ 2 - c 0 ^ 2 := fun i =>
    sub_nonneg.2 (pow_le_pow_left₀ h0.le (hle i) 2)
  refine ⟨fun i => (c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0, ?_, fun i => ?_, fun i => ?_⟩
  · intro i j hij
    have h1 : Real.sqrt (c i ^ 2 - c 0 ^ 2) ≤ Real.sqrt (c j ^ 2 - c 0 ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ (h0.le.trans (hle i)) (hc hij) 2) _)
    exact div_le_div_of_nonneg_right (add_le_add (hc hij) h1) h0.le
  · show 1 ≤ (c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0
    rw [le_div_iff₀ h0, one_mul]
    linarith [hle i, Real.sqrt_nonneg (c i ^ 2 - c 0 ^ 2)]
  · show 2 * c i * ((c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0) =
      c 0 * (1 + ((c i + Real.sqrt (c i ^ 2 - c 0 ^ 2)) / c 0) ^ 2)
    have h1 := Real.sq_sqrt (hnn i)
    generalize Real.sqrt (c i ^ 2 - c 0 ^ 2) = q at h1 ⊢
    have h2 : c 0 ≠ 0 := h0.ne'
    have h3 : (c i + q) / c 0 * c 0 = c i + q := div_mul_cancel₀ _ h2
    generalize (c i + q) / c 0 = x at h3 ⊢
    apply mul_right_cancel₀ h2
    linear_combination (c i - q - x * c 0) * h3 - h1

/-- `x ↦ x + 1/x` is increasing on `[1, ∞)`, in the form used for the new cosines. -/
theorem lk_cos_grow (g c C t r : ℝ) (hg : 0 < g) (ht : 1 ≤ t) (htr : t ≤ r)
    (h1 : 2 * c * t = g * (1 + t ^ 2)) (h2 : 2 * C * r = g * (1 + r ^ 2)) : c ≤ C := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have h3 : 0 ≤ g * ((r - t) * (r * t - 1)) :=
    mul_nonneg hg.le (mul_nonneg (sub_nonneg.2 htr) (by nlinarith))
  have h4 : C * (2 * r * t) - c * (2 * r * t) = g * ((r - t) * (r * t - 1)) := by
    linear_combination t * h2 - r * h1
  have h5 : c * (2 * r * t) ≤ C * (2 * r * t) := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- **Frame lemma.** Replace `P` by `P V` and take `B` with `diag t P V = B diag r`. Then
`X P V` and `Y B` are again in principal position, with larger cosines. -/
theorem lk_frame_full {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (c t : Fin 3 → ℝ) (hXY : Xᴴ * Y = lkD c) (h0 : 0 < c 0) (ht : Monotone t)
    (ht1 : ∀ i, 1 ≤ t i) (hct : ∀ i, 2 * c i * t i = c 0 * (1 + t i ^ 2)) {m : ℕ} (P : LkM 3 m)
    (hP : Pᴴ * P = 1) : ∃ (V : LkM m m) (r : Fin m → ℝ) (B : LkM 3 m) (C : Fin m → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Bᴴ * B = 1 ∧ lkD t * (P * V) = B * lkD r ∧ (∀ j, 1 ≤ r j) ∧
      (P * V)ᴴ * (P * V) = 1 ∧ (X * (P * V))ᴴ * (X * (P * V)) = 1 ∧ (Y * B)ᴴ * (Y * B) = 1 ∧
      (X * (P * V))ᴴ * (Y * B) = lkD C ∧ (∀ j, C j ≤ 1) ∧
      (∀ j, 2 * C j * r j = c 0 * (1 + r j ^ 2)) ∧
      ∀ (j : Fin m) (h : (j : ℕ) < 3), c ⟨j, h⟩ ≤ C j := by
  obtain ⟨V, r, B, hV1, hV2, hB, htB, hr1, htr⟩ := lk_frame t ht ht1 P hP
  have hW : (P * V)ᴴ * (P * V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hV1]
  have hXW : (X * (P * V))ᴴ * (X * (P * V)) = 1 := by
    rw [conjTranspose_mul X, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hW]
  have hYB : (Y * B)ᴴ * (Y * B) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, hY, Matrix.one_mul, hB]
  have hrne : ∀ j, r j ≠ 0 := fun j => (zero_lt_one.trans_le (hr1 j)).ne'
  have hBeq : B = lkD t * (P * V) * lkD fun j => (r j)⁻¹ := by
    rw [htB, Matrix.mul_assoc, lkD_mul, lkD_one _ fun j => mul_inv_cancel₀ (hrne j),
      Matrix.mul_one]
  have hct' : lkD c * lkD t = ((c 0 / 2 : ℝ) : ℂ) • (1 + lkD t * lkD t) := by
    rw [lkD_mul, lkD_mul]
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, lkD_app,
        lkD_app, smul_eq_mul]
      have h1 : c i * t i = c 0 / 2 * (1 + t i * t i) := by linear_combination hct i / 2
      rw [h1]
      push_cast
      ring
    · rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne h, lkD_ne _ h,
        lkD_ne _ h, add_zero, smul_zero]
  have htt : (P * V)ᴴ * (lkD t * lkD t) * (P * V) = lkD fun j => r j * r j := by
    have h1 : (P * V)ᴴ * (lkD t * lkD t) * (P * V) =
        (lkD t * (P * V))ᴴ * (lkD t * (P * V)) := by
      rw [conjTranspose_mul (lkD t), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, htB, conjTranspose_mul, lkD_star, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB,
      Matrix.one_mul, lkD_mul]
  have hC : (X * (P * V))ᴴ * (Y * B) =
      lkD fun j => c 0 / 2 * (1 + r j * r j) * (r j)⁻¹ := by
    have h1 : (X * (P * V))ᴴ * (Y * B) =
        (P * V)ᴴ * ((Xᴴ * Y) * B) := by
      rw [conjTranspose_mul X]
      simp only [Matrix.mul_assoc]
    have h2 : (P * V)ᴴ * (lkD c * (lkD t * (P * V) * lkD fun j => (r j)⁻¹)) =
        (P * V)ᴴ * (lkD c * lkD t) * (P * V) * lkD fun j => (r j)⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hXY, hBeq, h2, hct', Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.add_mul, hW, htt, Matrix.smul_mul]
    ext i j
    rw [Matrix.smul_apply, mul_diagonal, Matrix.add_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, lkD_app, lkD_app]
      push_cast
      ring
    · rw [Matrix.one_apply_ne h, lkD_ne _ h, lkD_ne _ h]
      ring
  have hCr : ∀ j, 2 * (c 0 / 2 * (1 + r j * r j) * (r j)⁻¹) * r j = c 0 * (1 + r j ^ 2) := by
    intro j
    have h1 : (r j)⁻¹ * r j = 1 := inv_mul_cancel₀ (hrne j)
    linear_combination (c 0 * (1 + r j * r j)) * h1
  exact ⟨V, r, B, _, hV1, hV2, hB, htB, hr1, hW, hXW, hYB, hC, lk_cos_le _ _ _ hXW hYB hC, hCr,
    fun j h => lk_cos_grow (c 0) _ _ (t ⟨j, h⟩) (r j) h0 (ht1 _) (htr j h) (hct _) (hCr j)⟩

/-! ## 10. The levels m = 1, 2 in principal bases with `c 0 > 0` -/

/-- The sines, as a decreasing sequence. -/
noncomputable def lkTau (c : Fin 3 → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (1 - (if h : j < 3 then c ⟨j, h⟩ else 1) ^ 2)

theorem lkTau_of_lt (c : Fin 3 → ℝ) (j : ℕ) (h : j < 3) :
    lkTau c j = Real.sqrt (1 - c ⟨j, h⟩ ^ 2) := by
  unfold lkTau
  rw [dif_pos h]

theorem lkTau_nonneg (c : Fin 3 → ℝ) (j : ℕ) : 0 ≤ lkTau c j := Real.sqrt_nonneg _

theorem lkTau_antitone (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) : Antitone (lkTau c) := by
  intro i j hij
  unfold lkTau
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  by_cases hj : j < 3
  · have hi : i < 3 := hij.trans_lt hj
    rw [dif_pos hj, dif_pos hi]
    exact pow_le_pow_left₀ (hc0 _) (hc (Fin.mk_le_mk.2 hij)) 2
  · rw [dif_neg hj]
    by_cases hi : i < 3
    · rw [dif_pos hi]
      exact pow_le_pow_left₀ (hc0 _) (hc1 _) 2
    · rw [dif_neg hi]

theorem lk_sines_tau {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (j : ℕ) (hj : j < 3) :
    (sines X Y hM).getD j 0 = lkTau c j := by
  rw [lkTau_of_lt c j hj]
  exact lk_sines_principal X Y c hc hc0 hXY hM ⟨j, hj⟩

theorem lk_trace_mul {d p : ℕ} (A : LkM d d) (X : LkM d 3) (a : LkM 3 p) :
    (X * a)ᴴ * A * (X * a) = aᴴ * (Xᴴ * A * X) * a := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Changes of one sign.** -/
theorem lk_same_sign {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (I : Finset (Fin 3)) (m : ℕ) (hI : I.card = m) (hmd : 2 * m ≤ d) :
    ∑ i ∈ I, ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hm3 : m ≤ 3 := by
    rw [← hI]
    exact (Finset.card_le_univ I).trans (by rw [Fintype.card_fin])
  obtain ⟨t, htm, ht1, hct⟩ := lk_mult c hc h0
  obtain ⟨a, ha, htrans⟩ := lk_transport _ _ hXA hYA t
    (fun i => zero_lt_one.trans_le (ht1 i)) I m hI
  obtain ⟨V, r, B, C, hV1, hV2, hB, htB, -, -, hXW, hYB, hC, -, -, hcC⟩ :=
    lk_frame_full X Y hX hY c t hXY h0 htm ht1 hct a ha
  have h1 := htrans B hB ⟨lkD r * Vᴴ, by
    rw [← Matrix.mul_assoc, ← htB, Matrix.mul_assoc, Matrix.mul_assoc a, hV2, Matrix.mul_one]⟩
  have h2 : ((X * (a * V))ᴴ * A * (X * (a * V))).trace = (aᴴ * (Xᴴ * A * X) * a).trace := by
    have h3 : (X * (a * V))ᴴ * A * (X * (a * V)) =
        Vᴴ * (aᴴ * (Xᴴ * A * X) * a * V) := by
      rw [lk_trace_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc _ V, hV2, Matrix.mul_one]
  have hcomp : ∀ e, e < m → ∀ i : Fin m, e ≤ (i : ℕ) → ∀ he : e < 3, c ⟨e, he⟩ ≤ C i :=
    fun e _ i hei he => (hc (Fin.mk_le_mk.2 hei)).trans (hcC i (i.2.trans_le hm3))
  have h4 := lk_traceT A hA (X * (a * V)) (Y * B) hmd (by rw [hXW, hYB]) (lkTau c)
    (lkTau_antitone c hc hc0 hc1) (lkTau_nonneg c)
    (fun e he => by
      rw [lkTau_of_lt c e (he.trans_le hm3)]
      exact lk_same _ _ hXW hYB C hC _ (hc0 _) (hc1 _) e he
        fun i hi => hcomp e he i hi (he.trans_le hm3))
    (fun e he => by
      rw [lkTau_of_lt c e (he.trans_le hm3)]
      exact lk_same _ _ hYB hXW C (lk_cos_symm _ _ C hC) _ (hc0 _) (hc1 _) e he
        fun i hi => hcomp e he i hi (he.trans_le hm3))
  rw [h2, lk_trace_mul] at h4
  exact h1.trans h4

/-- Normalisation of a nonzero vector. -/
theorem lk_unit {ι : Type*} [Fintype ι] (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ (r : ℝ) (w : ι → ℂ), 0 < r ∧ lkN w = 1 ∧ v = (r : ℂ) • w := by
  have h1 := lkN_pos v hv
  have h2 : 0 < Real.sqrt (lkN v) := Real.sqrt_pos.2 h1
  refine ⟨Real.sqrt (lkN v), (((Real.sqrt (lkN v))⁻¹ : ℝ) : ℂ) • v, h2, ?_, ?_⟩
  · have h3 := Real.sq_sqrt h1.le
    rw [lkN_smul]
    generalize Real.sqrt (lkN v) = s at h2 h3 ⊢
    rw [← h3, ← mul_pow, inv_mul_cancel₀ h2.ne', one_pow]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h2.ne', Complex.ofReal_one, one_smul]

theorem lk_diag_ne {t : Fin 3 → ℝ} (ht : ∀ i, 0 < t i) (v : Fin 3 → ℂ) (hv : lkN v = 1) :
    lkD t *ᵥ v ≠ 0 := by
  intro h
  have h1 : v = 0 := by
    funext i
    have h2 := congrFun h i
    rw [mulVec_diagonal] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (ht i).ne')
  rw [h1, lkN_zero] at hv
  exact zero_ne_one hv

/-- Both levels of the mixed case in dimension two. -/
theorem lk_mixed_levels {d : ℕ} (hd : 4 ≤ d) (X Y : LkM d 2) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (C : Fin 2 → ℝ) (hXY : Xᴴ * Y = lkD C) (hC1 : ∀ i, C i ≤ 1) (r : Fin 2 → ℝ)
    (hr : ∀ i, 1 ≤ r i) (c0 c1 : ℝ) (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hc1 : 0 ≤ c1)
    (hCr : ∀ i, 2 * C i * r i = c0 * (1 + r i ^ 2)) (hcC : c1 ≤ C 1)
    (a b a' b' : Fin 2 → ℂ) (ha : lkN a = 1) (hb : lkN b = 1) (ha' : lkN a' = 1)
    (hb' : lkN b' = 1) (ma mb : ℝ) (hmb0 : mb ≠ 0) (hma : (ma : ℂ) • a' = lkD r *ᵥ a)
    (hmb : (mb : ℂ) • b' = lkD r *ᵥ b) :
    (eigs _ (lk_gram_diff_herm (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)))).getD 0 0 ≤
      Real.sqrt (1 - c0 ^ 2) ∧
    (eigs _ (lk_gram_diff_herm (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)))).getD 1 0 ≤
      Real.sqrt (1 - c1 ^ 2) := by
  have hr0 : ∀ i, 0 < r i := fun i => zero_lt_one.trans_le (hr i)
  constructor
  · have hs := Real.sqrt_nonneg (1 - c0 ^ 2)
    have hcs := lk_sqrt_sq c0 hc0.le hc01
    generalize Real.sqrt (1 - c0 ^ 2) = sig at hs hcs ⊢
    obtain ⟨k, -, k1, k2, k3⟩ := lk_kappa c0 sig hc0.le hs hcs
    have htop : Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) =
        Module.finrank ℂ (Fin 2 → ℂ) := by rw [finrank_top]
    exact lk_mixed X Y hX hY C hXY hC1 r (fun i => (hr0 i).le) a b a' b' ha hb ha' hb' ma mb hmb0
      hma hmb c0 sig k hc0.le hs k1 k2 k3 ⊤ 0 (by omega)
      (by rw [htop, Module.finrank_fin_fun, zero_add]) (fun s _ i => Or.inl (hCr i))
  · have hC0 : 0 ≤ C 1 := hc1.trans hcC
    have hs := Real.sqrt_nonneg (1 - C 1 ^ 2)
    have hcs := lk_sqrt_sq (C 1) hC0 (hC1 1)
    have hle : Real.sqrt (1 - C 1 ^ 2) ≤ Real.sqrt (1 - c1 ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hc1 hcC 2) 1)
    refine le_trans ?_ hle
    generalize Real.sqrt (1 - C 1 ^ 2) = sig at hs hcs ⊢
    obtain ⟨k, -, k1, k2, k3⟩ := lk_kappa (C 1) sig hC0 hs hcs
    have hr1 : r 1 ≠ 0 := (hr0 1).ne'
    have hscale : ∀ (x y : Fin 2 → ℂ) (μ : ℝ), (μ : ℂ) • y = lkD r *ᵥ x →
        ((μ / r 1 : ℝ) : ℂ) • y = lkD (fun i => r i / r 1) *ᵥ x := by
      intro x y μ h
      funext i
      have h1 := congrFun h i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_div]
      linear_combination ((r 1 : ℂ))⁻¹ * h1
    have hdim := lk_ker_dim (fun _ : Fin 1 =>
      (a 0 • (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) -
        ((k : ℂ) * b 0) • (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)))
    rw [Module.finrank_fin_fun, Fintype.card_fin] at hdim
    refine lk_mixed X Y hX hY C hXY hC1 (fun i => r i / r 1)
      (fun i => (div_pos (hr0 i) (hr0 1)).le) a b a' b' ha hb ha' hb' (ma / r 1) (mb / r 1)
      (div_ne_zero hmb0 hr1) (hscale a a' ma hma) (hscale b b' mb hmb) (C 1) sig k hC0 hs k1 k2 k3
      _ 1 (by omega) hdim ?_
    intro s hsS
    refine Fin.forall_fin_two.2 ⟨Or.inr ?_, Or.inl ?_⟩
    · have h1 : a 0 * s 0 - ((k : ℂ) * b 0) * s 1 = 0 :=
        congrFun (LinearMap.mem_ker.1 hsS) (0 : Fin 1)
      linear_combination h1
    · show 2 * C 1 * (r 1 / r 1) = C 1 * (1 + (r 1 / r 1) ^ 2)
      rw [div_self hr1]
      ring

/-- **Changes of opposite signs**, two indices. -/
theorem lk_mixed_sign {d : ℕ} (hd : 4 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (i j : Fin 3) :
    ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) +
      ((eigs _ hYA).getD (j : ℕ) 0 - (eigs _ hXA).getD (j : ℕ) 0) ≤
      ∑ l ∈ Finset.range 2, spread A hA (l + 1) * lkTau c l := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨t, htm, ht1, hct⟩ := lk_mult c hc h0
  have ht0 : ∀ i, 0 < t i := fun i => zero_lt_one.trans_le (ht1 i)
  obtain ⟨a, ha, hta⟩ := lk_transport_one _ _ hXA hYA t ht0 i
  obtain ⟨b', hb', htb⟩ := lk_transport_one _ _ hYA hXA (fun i => (t i)⁻¹)
    (fun i => inv_pos.2 (ht0 i)) j
  obtain ⟨ma, a', hma0, ha', hma⟩ := lk_unit _ (lk_diag_ne ht0 a ha)
  obtain ⟨ρ, b, hρ0, hb, hρ⟩ := lk_unit _ (lk_diag_ne (fun i => inv_pos.2 (ht0 i)) b' hb')
  have h1 := hta a' ma ha' hma
  have h2 := htb b ρ hb hρ
  have hmb : lkD t *ᵥ b = ((ρ⁻¹ : ℝ) : ℂ) • b' := by
    have h3 : lkD t *ᵥ ((ρ : ℂ) • b) = b' := by
      rw [← hρ, mulVec_mulVec, lkD_mul, lkD_one _ fun i => mul_inv_cancel₀ (ht0 i).ne',
        one_mulVec]
    rw [← h3, mulVec_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ0.ne',
      Complex.ofReal_one, one_smul]
  -- a plane that contains `a` and `b`
  obtain ⟨P, hP, hPW⟩ := lk_compress (n := 2) (lkTwo a b) (by rw [Fintype.card_fin]) (by norm_num)
  obtain ⟨V, r, B, C, hV1, hV2, hB, htB, hr1, hW, hXW, hYB, hC, hC1, hCr, hcC⟩ :=
    lk_frame_full X Y hX hY c t hXY h0 htm ht1 hct P hP
  have hWW : ∀ x : Fin 3 → ℂ, P *ᵥ (Pᴴ *ᵥ x) = x → (P * V) *ᵥ ((P * V)ᴴ *ᵥ x) = x := by
    intro x hx
    have h3 : (P * V) * (P * V)ᴴ = P * Pᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul]
    rw [mulVec_mulVec, h3, ← mulVec_mulVec, hx]
  have hcolu : ∀ (x y : Fin 3 → ℂ) (s : Fin 2), P * (Pᴴ * lkTwo x y) = lkTwo x y →
      P *ᵥ (Pᴴ *ᵥ fun l => lkTwo x y l s) = fun l => lkTwo x y l s := by
    intro x y s h
    funext l
    have h3 := congrFun (congrFun h l) s
    rw [Matrix.mul_apply] at h3
    exact h3
  have hPa : (P * V) *ᵥ ((P * V)ᴴ *ᵥ a) = a := hWW a (hcolu a b 0 hPW)
  have hPb : (P * V) *ᵥ ((P * V)ᴴ *ᵥ b) = b := hWW b (hcolu a b 1 hPW)
  have hrange : ∀ (x x' : Fin 3 → ℂ) (μ : ℝ), μ ≠ 0 → (P * V) *ᵥ ((P * V)ᴴ *ᵥ x) = x →
      lkD t *ᵥ x = (μ : ℂ) • x' → (μ : ℂ) • (Bᴴ *ᵥ x') = lkD r *ᵥ ((P * V)ᴴ *ᵥ x) ∧
        B *ᵥ (Bᴴ *ᵥ x') = x' := by
    intro x x' μ hμ hx hxx
    have h3 : (μ : ℂ) • x' = B *ᵥ (lkD r *ᵥ ((P * V)ᴴ *ᵥ x)) := by
      rw [← hxx, mulVec_mulVec, ← htB, ← mulVec_mulVec, hx]
    have h4 : (μ : ℂ) • (Bᴴ *ᵥ x') = lkD r *ᵥ ((P * V)ᴴ *ᵥ x) := by
      rw [← mulVec_smul, h3, mulVec_mulVec, hB, one_mulVec]
    refine ⟨h4, ?_⟩
    have h5 : (μ : ℂ) • (B *ᵥ (Bᴴ *ᵥ x')) = (μ : ℂ) • x' := by rw [← mulVec_smul, h4, h3]
    have h6 := congrArg (fun v => ((μ : ℂ))⁻¹ • v) h5
    simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hμ), one_smul] at h6
    exact h6
  obtain ⟨ea, fa⟩ := hrange a a' ma hma0.ne' hPa hma
  obtain ⟨eb, fb⟩ := hrange b b' ρ⁻¹ (inv_ne_zero hρ0.ne') hPb hmb
  have nα : lkN ((P * V)ᴴ *ᵥ a) = 1 := by rw [← lk_iso (P * V) hW, hPa, ha]
  have nβ : lkN ((P * V)ᴴ *ᵥ b) = 1 := by rw [← lk_iso (P * V) hW, hPb, hb]
  have nα' : lkN (Bᴴ *ᵥ a') = 1 := by rw [← lk_iso B hB, fa, ha']
  have nβ' : lkN (Bᴴ *ᵥ b') = 1 := by rw [← lk_iso B hB, fb, hb']
  have e1 : (X * (P * V)) *ᵥ ((P * V)ᴴ *ᵥ a) = X *ᵥ a := by rw [← mulVec_mulVec, hPa]
  have e2 : (X * (P * V)) *ᵥ ((P * V)ᴴ *ᵥ b) = X *ᵥ b := by rw [← mulVec_mulVec, hPb]
  have e3 : (Y * B) *ᵥ (Bᴴ *ᵥ a') = Y *ᵥ a' := by rw [← mulVec_mulVec, fa]
  have e4 : (Y * B) *ᵥ (Bᴴ *ᵥ b') = Y *ᵥ b' := by rw [← mulVec_mulVec, fb]
  obtain ⟨g0, g1⟩ := lk_mixed_levels hd (X * (P * V)) (Y * B) hXW hYB C hC hC1 r hr1 (c 0) (c 1) h0
    (hc1 0) (hc0 1) hCr (hcC 1 (by norm_num)) _ _ _ _ nα nβ nα' nβ' ma ρ⁻¹
    (inv_ne_zero hρ0.ne') ea eb
  obtain ⟨g0', g1'⟩ := lk_mixed_levels hd (X * (P * V)) (Y * B) hXW hYB C hC hC1 r hr1 (c 0) (c 1)
    h0 (hc1 0) (hc0 1) hCr (hcC 1 (by norm_num)) _ _ _ _ nβ nα nβ' nα' ρ⁻¹ ma hma0.ne' eb ea
  simp only [e1, e2, e3, e4] at g0 g1 g0' g1'
  have hswap : lkTwo (Y *ᵥ a') (X *ᵥ b) * (lkTwo (Y *ᵥ a') (X *ᵥ b))ᴴ -
      lkTwo (X *ᵥ a) (Y *ᵥ b') * (lkTwo (X *ᵥ a) (Y *ᵥ b'))ᴴ =
      lkTwo (X *ᵥ b) (Y *ᵥ a') * (lkTwo (X *ᵥ b) (Y *ᵥ a'))ᴴ -
      lkTwo (Y *ᵥ b') (X *ᵥ a) * (lkTwo (Y *ᵥ b') (X *ᵥ a))ᴴ := by
    rw [lkTwo_gram (Y *ᵥ a'), lkTwo_gram (X *ᵥ a)]
  have hform : ∀ (Z : LkM d 3) (x : Fin 3 → ℂ),
      lkR (Z *ᵥ x) (A *ᵥ (Z *ᵥ x)) = lkR x ((Zᴴ * A * Z) *ᵥ x) := by
    intro Z x
    exact (congrArg Complex.re (sp_compress Z A x)).symm
  have htr1 : ∀ u w : Fin d → ℂ, lkN u = 1 → lkN w = 1 →
      ((lkTwo u w)ᴴ * lkTwo u w).trace = 2 := by
    intro u w hu hw
    have h3 : ∀ x : Fin d → ℂ, lkN x = 1 → star x ⬝ᵥ x = 1 := by
      intro x hx
      have h4 : star x ⬝ᵥ x = ((∑ l, ‖x l‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun l _ => sp_star_mul (x l)
      have h5 : (∑ l, ‖x l‖ ^ 2 : ℝ) = 1 := by
        rw [← sp_norm_dot]
        exact hx
      rw [h4, h5, Complex.ofReal_one]
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    have h6 := h3 u hu
    have h7 := h3 w hw
    have h8 : star u ⬝ᵥ u + star w ⬝ᵥ w = 2 := by
      rw [h6, h7]
      norm_num
    exact h8
  have h5 := lk_traceT A hA (lkTwo (X *ᵥ a) (Y *ᵥ b')) (lkTwo (Y *ᵥ a') (X *ᵥ b)) (by omega)
    (by
      rw [htr1 _ _ ((lk_iso X hX a).trans ha) ((lk_iso Y hY b').trans hb'),
        htr1 _ _ ((lk_iso Y hY a').trans ha') ((lk_iso X hX b).trans hb)])
    (lkTau c) (lkTau_antitone c hc hc0 hc1) (lkTau_nonneg c)
    (fun e he => by
      interval_cases e
      · rw [lkTau_of_lt c 0 (by norm_num)]
        exact g0
      · rw [lkTau_of_lt c 1 (by norm_num)]
        exact g1)
    (fun e he => by
      rw [lk_eigs_congr hswap _ (lk_gram_diff_herm _ _)]
      interval_cases e
      · rw [lkTau_of_lt c 0 (by norm_num)]
        exact g0'
      · rw [lkTau_of_lt c 1 (by norm_num)]
        exact g1')
  rw [lkTwo_trace, lkTwo_trace, hform, hform, hform, hform] at h5
  linarith

/-- In dimension 3 all frames are unitary and nothing changes. -/
theorem lk_dim_three (A : LkM 3 3) (hA : A.IsHermitian) (X : LkM 3 3) (hX : Xᴴ * X = 1)
    (hXA : (Xᴴ * A * X).IsHermitian) (i : ℕ) (hi : i < 3) :
    (eigs _ hXA).getD i 0 = (eigs A hA).getD i 0 :=
  lk_eigs_unitary A X hX (mul_eq_one_comm.1 hX) hA hXA i hi

/-- Levels 1 and 2 in principal bases with positive cosines. -/
theorem lk_level {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (I : Finset (Fin 3)) (hI : I.card = m) :
    ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
  have h3 := three_le_of_isometry X hX
  have hYX := lk_cos_symm X Y c hXY
  rcases hm with rfl | rfl
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hI
    have h1 := lk_same_sign A hA X Y hX hY c hc h0 hXY hXA hYA {i} 1 hI (by omega)
    have h2 := lk_same_sign A hA Y X hY hX c hc h0 hYX hYA hXA {i} 1 hI (by omega)
    rw [Finset.sum_singleton] at h1 h2 ⊢
    exact abs_le.2 ⟨by linarith, h1⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hI
    by_cases hd : 4 ≤ d
    · have h1 := lk_same_sign A hA X Y hX hY c hc h0 hXY hXA hYA {i, j} 2 hI (by omega)
      have h2 := lk_same_sign A hA Y X hY hX c hc h0 hYX hYA hXA {i, j} 2 hI (by omega)
      have h4 := lk_mixed_sign hd A hA X Y hX hY c hc h0 hXY hXA hYA i j
      have h5 := lk_mixed_sign hd A hA X Y hX hY c hc h0 hXY hXA hYA j i
      rw [Finset.sum_pair hij] at h1 h2 ⊢
      rcases abs_cases ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) with
        ⟨e1, -⟩ | ⟨e1, -⟩ <;>
      rcases abs_cases ((eigs _ hXA).getD (j : ℕ) 0 - (eigs _ hYA).getD (j : ℕ) 0) with
        ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      rw [e1, e2] <;> linarith
    · obtain rfl : d = 3 := by omega
      have hz : ∀ l : Fin 3, |(eigs _ hXA).getD (l : ℕ) 0 - (eigs _ hYA).getD (l : ℕ) 0| = 0 := by
        intro l
        rw [lk_dim_three A hA X hX hXA l l.2, lk_dim_three A hA Y hY hYA l l.2, sub_self, abs_zero]
      rw [Finset.sum_congr rfl fun l _ => hz l, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (sp_spread_nonneg A hA _) (lkTau_nonneg c l)

/-! ## 11. Continuity of the eigenvalues and the limit `c 0 → 0` -/

theorem lk_entry_bound {n : ℕ} (M : LkM n n) (v : Fin n → ℂ) :
    |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ (∑ i, ∑ j, ‖M i j‖) * (star v ⬝ᵥ v).re := by
  have hv : ∀ i j, ‖v i‖ * ‖v j‖ ≤ (star v ⬝ᵥ v).re := by
    intro i j
    rw [sp_norm_dot]
    have h1 := Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ j)
    have h1' : ‖v i‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := h1
    have h2' : ‖v j‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := h2
    nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
  have h1 : star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, star (v i) * (M i j * v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show star (v i) * ∑ j, M i j * v j = _
    rw [Finset.mul_sum]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h2 := mul_le_mul_of_nonneg_left (hv i j) (norm_nonneg (M i j))
  linarith

/-- Ordered eigenvalues are continuous. -/
theorem lk_eigs_cont {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) (i : ℕ) (hi : i < n) :
    Continuous fun x => (eigs (f x) (hH x)).getD i 0 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hg : Continuous fun y => ∑ i, ∑ j, ‖(f y - f x) i j‖ :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hf.sub continuous_const).matrix_elem a b).norm
  have hg0 : ∑ i, ∑ j, ‖(f x - f x) i j‖ = 0 := by
    simp only [sub_self, Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
  have hlim : Filter.Tendsto (fun y => ∑ i, ∑ j, ‖(f y - f x) i j‖) (nhds x) (nhds 0) := by
    have h := hg.tendsto x
    rw [hg0] at h
    exact h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun y => dist_nonneg) (fun y => ?_) hlim)
  rw [Real.dist_eq]
  exact weyl_proved (f y) (f x) (hH y) (hH x) _ (fun v => lk_entry_bound _ v) i hi

/-- The rotated frame: `(Y + |e| X) / √(1 + 2 |e| c + e²)`. -/
noncomputable def lkTilt {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (e : ℝ) : LkM d 3 :=
  (Y + ((|e| : ℝ) : ℂ) • X) * lkD fun i => (Real.sqrt (1 + 2 * |e| * c i + |e| ^ 2))⁻¹

theorem lkTilt_cont {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i) :
    Continuous (lkTilt X Y c) := by
  show Continuous fun e : ℝ => (Y + ((|e| : ℝ) : ℂ) • X) *
    lkD fun i => (Real.sqrt (1 + 2 * |e| * c i + |e| ^ 2))⁻¹
  refine Continuous.matrix_mul ?_ (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
  · exact continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_abs).smul continuous_const)
  · have h1 : Continuous fun e : ℝ => Real.sqrt (1 + 2 * |e| * c i + |e| ^ 2) := by fun_prop
    refine Complex.continuous_ofReal.comp (h1.inv₀ fun e => ?_)
    have h2 : 0 < 1 + 2 * |e| * c i + |e| ^ 2 := by
      have := mul_nonneg (abs_nonneg e) (hc0 i)
      nlinarith [sq_nonneg |e|]
    exact (Real.sqrt_pos.2 h2).ne'

theorem lkTilt_zero {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) : lkTilt X Y c 0 = Y := by
  have hs : ∀ i, (Real.sqrt (1 + 2 * |(0 : ℝ)| * c i + |(0 : ℝ)| ^ 2))⁻¹ = 1 := by
    intro i
    rw [abs_zero, show (1 : ℝ) + 2 * 0 * c i + 0 ^ 2 = 1 by ring, Real.sqrt_one, inv_one]
  unfold lkTilt
  rw [lkD_one _ hs, Matrix.mul_one, abs_zero, Complex.ofReal_zero, zero_smul, add_zero]

/-- The rotated frame is orthonormal, principal, and its cosines are larger. -/
theorem lk_tilt {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hXY : Xᴴ * Y = lkD c) (e : ℝ)
    (he : e ≠ 0) : ∃ c' : Fin 3 → ℝ, (lkTilt X Y c e)ᴴ * lkTilt X Y c e = 1 ∧
      Xᴴ * lkTilt X Y c e = lkD c' ∧ Monotone c' ∧ 0 < c' 0 ∧ ∀ i, c i ≤ c' i := by
  have hYX := lk_cos_symm X Y c hXY
  have hx : 0 < |e| := abs_pos.2 he
  unfold lkTilt
  generalize |e| = x at hx ⊢
  have hN : ∀ i, 0 < 1 + 2 * x * c i + x ^ 2 := by
    intro i
    have := mul_nonneg hx.le (hc0 i)
    nlinarith [sq_nonneg x]
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, ∀ i, n i = Real.sqrt (1 + 2 * x * c i + x ^ 2) :=
    ⟨_, fun i => rfl⟩
  have hn2 : ∀ i, n i ^ 2 = 1 + 2 * x * c i + x ^ 2 := fun i => by
    rw [hn i, Real.sq_sqrt (hN i).le]
  have hn0 : ∀ i, 0 < n i := fun i => by
    rw [hn i]
    exact Real.sqrt_pos.2 (hN i)
  have hfun : (fun i => (Real.sqrt (1 + 2 * x * c i + x ^ 2))⁻¹) = fun i => (n i)⁻¹ :=
    funext fun i => by rw [hn i]
  rw [hfun]
  have hsq : ∀ i, ((x + c i) * (n i)⁻¹) ^ 2 = 1 - (1 - c i ^ 2) / (1 + 2 * x * c i + x ^ 2) := by
    intro i
    have h1 := (hN i).ne'
    rw [mul_pow, inv_pow, hn2 i, ← div_eq_mul_inv, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h1]
    ring
  have hnn : ∀ i, 0 ≤ (x + c i) * (n i)⁻¹ := fun i =>
    mul_nonneg (add_nonneg hx.le (hc0 i)) (inv_nonneg.2 (hn0 i).le)
  have hq : ∀ i, 0 ≤ 1 - c i ^ 2 := fun i => by nlinarith [hc0 i, hc1 i]
  refine ⟨fun i => (x + c i) * (n i)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (Y + (x : ℂ) • X)ᴴ * (Y + (x : ℂ) • X) = lkD fun i => n i ^ 2 := by
      have h2 : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
      rw [conjTranspose_add, conjTranspose_smul, h2, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hX, hY,
        hXY, hYX]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
          smul_eq_mul, hn2]
        push_cast
        ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, add_zero]
    rw [conjTranspose_mul, lkD_star, Matrix.mul_assoc, ← Matrix.mul_assoc (Y + (x : ℂ) • X)ᴴ, h1,
      lkD_mul, lkD_mul]
    refine lkD_one _ fun i => ?_
    have h3 := (hn0 i).ne'
    field_simp
  · rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, hX, hXY]
    ext i j
    rw [mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
        smul_eq_mul]
      push_cast
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, add_zero, zero_mul]
  · intro i j hij
    refine le_of_sq_le_sq ?_ (hnn j)
    show ((x + c i) * (n i)⁻¹) ^ 2 ≤ ((x + c j) * (n j)⁻¹) ^ 2
    rw [hsq i, hsq j]
    refine sub_le_sub_left ?_ 1
    have h1 := hc hij
    exact div_le_div₀ (hq i) (sub_le_sub_left (pow_le_pow_left₀ (hc0 i) h1 2) 1) (hN i)
      (by nlinarith [mul_le_mul_of_nonneg_left h1 hx.le])
  · exact mul_pos (add_pos_of_pos_of_nonneg hx (hc0 0)) (inv_pos.2 (hn0 0))
  · intro i
    refine le_of_sq_le_sq ?_ (hnn i)
    show c i ^ 2 ≤ ((x + c i) * (n i)⁻¹) ^ 2
    rw [hsq i]
    have h1 : (1 - c i ^ 2) / (1 + 2 * x * c i + x ^ 2) ≤ 1 - c i ^ 2 :=
      div_le_self (hq i) (by nlinarith [mul_nonneg hx.le (hc0 i), sq_nonneg x])
    linarith

/-- Levels 1 and 2 in principal bases. -/
theorem lk_level_all {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (I : Finset (Fin 3)) (hI : I.card = m) :
    ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hH : ∀ e, ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian := fun e =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hYc := lkTilt_cont X Y c hc0
  have hcont : Continuous fun e => ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 -
      (eigs _ (hH e)).getD (i : ℕ) 0| := by
    refine continuous_finsetSum _ fun i _ => (continuous_const.sub ?_).abs
    exact lk_eigs_cont (fun e => (lkTilt X Y c e)ᴴ * A * lkTilt X Y c e)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  have h0 : ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| =
      ∑ i ∈ I, |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ (hH 0)).getD (i : ℕ) 0| := by
    rw [lk_eigs_congr (by rw [lkTilt_zero]) (hH 0) hYA]
  rw [h0]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := lk_tilt X Y hX hY c hc hc0 hc1 hXY e he
  refine (lk_level A hA X _ hX h1 c' h3 h4 h2 hXA (hH e) m hm I hI).trans ?_
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sp_spread_nonneg A hA _)
  unfold lkTau
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  by_cases hj : j < 3
  · rw [dif_pos hj, dif_pos hj]
    exact pow_le_pow_left₀ (hc0 _) (h5 _) 2
  · rw [dif_neg hj, dif_neg hj]

theorem lk_subset (m : ℕ) (hm : m = 1 ∨ m = 2) : SubsetBound 3 m := by
  intro d A X Y hA hX hY hM hXX hYY I hI
  obtain ⟨X', Y', c, hX', hY', hXY, hc, hc0, -, eX, eY, eS⟩ := lk_principal X Y hXX hYY
  have h1 := isHermitian_conjTranspose_mul_mul X' hA
  have h2 := isHermitian_conjTranspose_mul_mul Y' hA
  have h3 := isHermitian_conjTranspose_mul_self (X'ᴴ * Y')
  have h := lk_level_all A hA X' Y' hX' hY' c hc hc0 hXY h1 h2 m hm I hI
  have hl : ∑ i ∈ I, |(eigs _ hX).getD (i : ℕ) 0 - (eigs _ hY).getD (i : ℕ) 0| =
      ∑ i ∈ I, |(eigs _ h1).getD (i : ℕ) 0 - (eigs _ h2).getD (i : ℕ) 0| :=
    Finset.sum_congr rfl fun i _ => by rw [eX A hA h1 hX i i.2, eY A hA h2 hY i i.2]
  have hr : ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 =
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * lkTau c j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj3 : j < 3 := by
      have h4 := Finset.mem_range.1 hj
      rcases hm with rfl | rfl <;> omega
    rw [← eS h3 hM j hj3, lk_sines_tau X' Y' c hc hc0 hXY h3 j hj3]
  rw [hl, hr]
  exact h

/-- **Step 5, m = 1.** -/
theorem subsetBound_three_one_proved : SubsetBound 3 1 := lk_subset 1 (Or.inl rfl)

/-- **Step 5, m = 2.** -/
theorem subsetBound_three_two_proved : SubsetBound 3 2 := lk_subset 2 (Or.inr rfl)


end OMA.S_g_knyazev_argentati_sine.K3
