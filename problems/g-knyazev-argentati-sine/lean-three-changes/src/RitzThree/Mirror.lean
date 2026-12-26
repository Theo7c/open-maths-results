import RitzThree.PlusPlusMinus

/-!
The mirrored patterns `(+,-,-)`, `(-,-,+)`, `(-,+,+)` from `ppm_bound`, by `A ↦ -A` and by swapping
`X` and `Y`; then one theorem for every sign pattern of three changes with at most one switch.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. The change `A ↦ -A` -/

theorem spread_neg {d : ℕ} (A : Mat d d) (hA : A.IsHermitian) (hA' : (-A).IsHermitian) (j : ℕ) :
    spread (-A) hA' j = spread A hA j := by
  unfold spread
  by_cases h : 1 ≤ j ∧ 2 * j ≤ d
  · rw [if_pos h, if_pos h, lk_eigs_neg A hA hA' (j - 1) (by omega),
      lk_eigs_neg A hA hA' (d - j) (by omega), show d - 1 - (j - 1) = d - j by omega,
      show d - 1 - (d - j) = j - 1 by omega]
    ring
  · rw [if_neg h, if_neg h]

theorem compress_neg {d k : ℕ} (A : Mat d d) (Z : Mat d k) : Zᴴ * (-A) * Z = -(Zᴴ * A * Z) := by
  rw [Matrix.mul_neg, Matrix.neg_mul]

theorem eig_compress_neg {d k : ℕ} (A : Mat d d) (Z : Mat d k) (h : (Zᴴ * A * Z).IsHermitian)
    (h' : (Zᴴ * (-A) * Z).IsHermitian) (r : Fin k) :
    (eigs _ h').getD r.val 0 = -(eigs _ h).getD (Fin.rev r).val 0 := by
  have h2 : (-(Zᴴ * A * Z)).IsHermitian := h.neg
  rw [lk_eigs_congr (compress_neg A Z) h' h2, lk_eigs_neg _ h h2 r.val r.2, Fin.val_rev,
    show k - 1 - r.val = k - (r.val + 1) by omega]

theorem change_neg {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hX' : (Xᴴ * (-A) * X).IsHermitian)
    (hY' : (Yᴴ * (-A) * Y).IsHermitian) (r : Fin k) :
    change hX' hY' r = -change hX hY (Fin.rev r) := by
  unfold Endpoint.change
  rw [eig_compress_neg A X hX hX', eig_compress_neg A Y hY hY']
  ring

theorem rhs_neg {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hA : A.IsHermitian)
    (hA' : (-A).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) :
    rhs hA' hM m = rhs hA hM m := by
  unfold rhs
  exact Finset.sum_congr rfl fun j _ => by rw [spread_neg A hA hA']

/-! ## 2. Swapping `X` and `Y` -/

theorem gram_sq {k : ℕ} (M U V : Mat k k) (c : Fin k → ℝ) (hU : Uᴴ * U = 1)
    (h : M = U * lkD c * Vᴴ) : Mᴴ * M = V * lkD (fun i => c i * c i) * Vᴴ := by
  have h1 : (U * lkD c * Vᴴ)ᴴ * (U * lkD c * Vᴴ) = V * (lkD c * (Uᴴ * U) * lkD c) * Vᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, lkD_star]
    simp only [Matrix.mul_assoc]
  rw [h, h1, hU, Matrix.mul_one, lkD_mul]

theorem rhs_swap {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hA : A.IsHermitian) (hXX : Isometry X)
    (hYY : Isometry Y) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hM' : ((Yᴴ * X)ᴴ * (Yᴴ * X)).IsHermitian) (m : ℕ) (hm : m ≤ k) :
    rhs hA hM' m = rhs hA hM m := by
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hP⟩ := principalChange_proved X Y hXX hYY
  have h1 : (X * U)ᴴ * (Y * V) = lkD c := hP.2.2.1
  have hmono : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have hq : Monotone fun i => c i * c i := fun a b hab => mul_self_le_mul_self (h0 a) (hmono hab)
  have h2 : Xᴴ * Y = U * lkD c * Vᴴ := by
    have h3 : U * ((X * U)ᴴ * (Y * V)) * Vᴴ = (U * Uᴴ) * (Xᴴ * Y) * (V * Vᴴ) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [← h1, h3, hU2, hV2, Matrix.one_mul, Matrix.mul_one]
  have h4 : Yᴴ * X = V * lkD c * Uᴴ := by
    have h5 : Yᴴ * X = (Xᴴ * Y)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h5, h2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, lkD_star,
      Matrix.mul_assoc]
  unfold rhs
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.1 hj) hm
  rw [lk_sines_getD _ _ hM' j hjk, lk_sines_getD _ _ hM j hjk]
  have e1 := lk_eigs_of_mono _ V hM _ hq hV1 hV2 (gram_sq _ U V c hU1 h2) ⟨k - 1 - j, by omega⟩
  have e2 := lk_eigs_of_mono _ U hM' _ hq hU1 hU2 (gram_sq _ V U c hV1 h4) ⟨k - 1 - j, by omega⟩
  rw [show (eigs _ hM').getD (k - 1 - j) 0 = _ from e2, show (eigs _ hM).getD (k - 1 - j) 0 = _ from e1]

/-! ## 3. The mirrored patterns -/

theorem three_le {k : ℕ} {i j l : Fin k} (hij : i < j) (hjl : j < l) : 3 ≤ k := by
  have h1 := l.2
  have h2 := Fin.lt_def.1 hij
  have h4 := Fin.lt_def.1 hjl
  omega

/-- `(+,-,-)`, from `(+,+,-)` for `-A`. -/
theorem pmm_bound {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    change hX hY i - change hX hY j - change hX hY l ≤ rhs hA hM 3 := by
  have hA' : (-A).IsHermitian := hA.neg
  have hX' := isHermitian_conjTranspose_mul_mul X hA'
  have hY' := isHermitian_conjTranspose_mul_mul Y hA'
  have h := ppm_bound (-A) X Y hA' hX' hY' hM hXX hYY (Fin.rev l) (Fin.rev j) (Fin.rev i)
    (Fin.rev_lt_rev.2 hjl) (Fin.rev_lt_rev.2 hij)
  rw [change_neg hX hY hX' hY', change_neg hX hY hX' hY', change_neg hX hY hX' hY', Fin.rev_rev,
    Fin.rev_rev, Fin.rev_rev, rhs_neg hA hA'] at h
  linarith

/-- `(-,-,+)`, from `(+,+,-)` with `X` and `Y` exchanged. -/
theorem mmp_bound {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    -change hX hY i - change hX hY j + change hX hY l ≤ rhs hA hM 3 := by
  have hM' := isHermitian_conjTranspose_mul_self (Yᴴ * X)
  have h := ppm_bound A Y X hA hY hX hM' hYY hXX i j l hij hjl
  rw [change_swap hX hY, change_swap hX hY, change_swap hX hY,
    rhs_swap hA hXX hYY hM hM' 3 (three_le hij hjl)] at h
  linarith

/-- `(-,+,+)`, from `(+,-,-)` with `X` and `Y` exchanged. -/
theorem mpp_bound {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    -change hX hY i + change hX hY j + change hX hY l ≤ rhs hA hM 3 := by
  have hM' := isHermitian_conjTranspose_mul_self (Yᴴ * X)
  have h := pmm_bound A Y X hA hY hX hM' hYY hXX i j l hij hjl
  rw [change_swap hX hY, change_swap hX hY, change_swap hX hY,
    rhs_swap hA hXX hYY hM hM' 3 (three_le hij hjl)] at h
  linarith

/-- Three changes of the same sign. -/
theorem ppp_bound {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    |change hX hY i + change hX hY j + change hX hY l| ≤ rhs hA hM 3 := by
  classical
  have h := same_sign_partial A X Y hA hX hY hM hXX hYY {i, j, l}
  have h1 : i ∉ ({j, l} : Finset (Fin k)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij.ne, (hij.trans hjl).ne⟩
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair hjl.ne, Finset.sum_insert h1,
    Finset.sum_pair hjl.ne, ← add_assoc] at h
  exact h

/-- **Three changes whose signs `s, t, u` switch at most once**, every `k` and every `d`. -/
theorem one_switch {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) (s t u : ℝ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hu : u = 1 ∨ u = -1) (h : s = t ∨ t = u) :
    s * change hX hY i + t * change hX hY j + u * change hX hY l ≤ rhs hA hM 3 := by
  have h0 := abs_le.1 (ppp_bound A X Y hA hX hY hM hXX hYY i j l hij hjl)
  have h1 := ppm_bound A X Y hA hX hY hM hXX hYY i j l hij hjl
  have h2 := pmm_bound A X Y hA hX hY hM hXX hYY i j l hij hjl
  have h3 := mmp_bound A X Y hA hX hY hM hXX hYY i j l hij hjl
  have h4 := mpp_bound A X Y hA hX hY hM hXX hYY i j l hij hjl
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
  · linarith [h0.2]
  · linarith
  · exfalso
    rcases h with h | h <;> norm_num at h
  · linarith
  · linarith
  · exfalso
    rcases h with h | h <;> norm_num at h
  · linarith
  · linarith [h0.1]

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.rhs_swap
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.pmm_bound
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.mmp_bound
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.mpp_bound
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.one_switch
