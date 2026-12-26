/-
LINK 3, part E. The admissible multipliers form a convex compact set, and separation in the
space of pairs of skew-Hermitian matrices gives the two stationarity equations.
-/
import RitzK3.MultipliersD
import RitzK3.Foundations

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix Filter Topology
open scoped ComplexOrder

/-! ## 1. Admissible multipliers -/

/-- Projector on the eigenspace of level `t`. -/
noncomputable def mlP (U : LkM 3 3) (h : Fin 3 → ℝ) (t : ℝ) : LkM 3 3 :=
  U * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Uᴴ

structure MlAdm (H U : LkM 3 3) (h e : Fin 3 → ℝ) (M : LkM 3 3) : Prop where
  herm : Mᴴ = M
  contr : ∀ v, lkN (M *ᵥ v) ≤ lkN v
  comm : M * H = H * M
  tr : ∀ t : ℝ, (M * mlP U h t).trace = ∑ i, if h i = t then (e i : ℂ) else 0
  val : (H * M).trace = ((∑ i, e i * h i : ℝ) : ℂ)

/-- Real combination of complex matrices, written with complex scalars. -/
noncomputable def mlLc {m n : ℕ} (a b : ℝ) (P Q : LkM m n) : LkM m n := (a : ℂ) • P + (b : ℂ) • Q

theorem ml_lc {m n : ℕ} (a b : ℝ) (M N : Fin m → Fin n → ℂ) : a • M + b • N = mlLc a b M N := by
  funext i j
  show a • M i j + b • N i j = (a : ℂ) * M i j + (b : ℂ) * N i j
  rw [Complex.real_smul, Complex.real_smul]

theorem ml_adm_comb (H U : LkM 3 3) (h e : Fin 3 → ℝ) (M N : LkM 3 3) (hM : MlAdm H U h e M)
    (hN : MlAdm H U h e N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    MlAdm H U h e (mlLc a b M N) := by
  have hab' : (a : ℂ) + b = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  have sa : Star.star (a : ℂ) = a := Complex.conj_ofReal _
  have sb : Star.star (b : ℂ) = b := Complex.conj_ofReal _
  unfold mlLc
  refine ⟨?_, fun v => ?_, ?_, fun t => ?_, ?_⟩
  · rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, sa, sb, hM.herm, hN.herm]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, lkN_add, lkN_smul, lkN_smul,
      lkR_smul, lkR_comm, lkR_smul]
    have h1 := lkN_nonneg (N *ᵥ v - M *ᵥ v)
    rw [lkN_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left (hM.contr v) ha
    have h3 := mul_le_mul_of_nonneg_left (hN.contr v) hb
    have h4 := mul_nonneg (mul_nonneg ha hb) h1
    have h5 : b = 1 - a := by linarith
    subst h5
    linarith
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, hM.comm, hN.comm]
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul,
      hM.tr, hN.tr, ← add_smul, hab', one_smul]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      hM.val, hN.val, ← add_smul, hab', one_smul]

theorem ml_adm_convex (H U : LkM 3 3) (h e : Fin 3 → ℝ) :
    Convex ℝ {M : Fin 3 → Fin 3 → ℂ | MlAdm H U h e M} := by
  intro M hM N hN a b ha hb hab
  show MlAdm H U h e (a • M + b • N)
  rw [ml_lc]
  exact ml_adm_comb H U h e M N hM hN a b ha hb hab

theorem ml_adm_compact (H U : LkM 3 3) (h e : Fin 3 → ℝ) :
    IsCompact {M : LkM 3 3 | MlAdm H U h e M} := by
  refine ml_compact _ ?_ fun M hM => ml_norm_le M hM.contr
  have hE : {M : LkM 3 3 | MlAdm H U h e M} = {M | Mᴴ = M} ∩ ((⋂ v, {M | lkN (M *ᵥ v) ≤ lkN v}) ∩
      ({M | M * H = H * M} ∩ ((⋂ t : ℝ, {M | (M * mlP U h t).trace =
        ∑ i, if h i = t then (e i : ℂ) else 0}) ∩
        {M | (H * M).trace = ((∑ i, e i * h i : ℝ) : ℂ)}))) := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [hE]
  have hi : Continuous fun M : LkM 3 3 => M := continuous_id
  refine (isClosed_eq hi.matrix_conjTranspose hi).inter ((isClosed_iInter fun v => ?_).inter
    ((isClosed_eq (hi.matrix_mul continuous_const) (continuous_const.matrix_mul hi)).inter
      ((isClosed_iInter fun t => isClosed_eq (hi.matrix_mul continuous_const).matrix_trace
        continuous_const).inter
        (isClosed_eq (continuous_const.matrix_mul hi).matrix_trace continuous_const))))
  have hv : Continuous fun M : LkM 3 3 => M *ᵥ v := hi.matrix_mulVec continuous_const
  refine isClosed_le ?_ continuous_const
  exact Complex.continuous_re.comp (hv.star.dotProduct hv)

/-- Every diagonalising frame gives an admissible multiplier. -/
theorem ml_adm_mem (H U W : LkM 3 3) (h e : Fin 3 → ℝ) (he : ∀ i, e i * e i = 1)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hHU : H = U * lkD h * Uᴴ) (hHW : H = W * lkD h * Wᴴ) :
    MlAdm H U h e (W * lkD e * Wᴴ) := by
  have cn : ∀ a b : LkM 3 3, W * a * Wᴴ * (W * b * Wᴴ) = W * (a * b) * Wᴴ := by
    intro a b
    calc _ = W * a * (Wᴴ * W) * b * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have tn : ∀ a : LkM 3 3, (W * a * Wᴴ).trace = a.trace := by
    intro a
    rw [trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hs : (W * lkD e * Wᴴ)ᴴ = W * lkD e * Wᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, lkD_star,
      Matrix.mul_assoc]
  refine ⟨hs, fun v => ?_, ?_, fun t => ?_, ?_⟩
  · refine (lk_iso _ ?_ v).le
    rw [hs, cn, lkD_mul, lkD_one _ he, Matrix.mul_one]
    exact mul_eq_one_comm.1 hW
  · rw [hHW, cn, cn, lkD_mul, lkD_mul]
    simp only [mul_comm]
  · -- the projector does not depend on the frame
    have hP : mlP U h t = mlP W h t := by
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = Uᴴ * W := ⟨_, rfl⟩
      have h1 : lkD h * Z = Z * lkD h := by
        have e1 : Uᴴ * H * W = lkD h * Z := by
          rw [hHU, hZ]
          calc _ = (Uᴴ * U) * (lkD h * (Uᴴ * W)) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU, Matrix.one_mul]
        have e2 : Uᴴ * H * W = Z * lkD h := by
          rw [hHW, hZ]
          calc _ = Uᴴ * W * lkD h * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hW, Matrix.mul_one]
        rw [← e1, e2]
      have h2 : Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Z =
          Z * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) := by
        ext i j
        have h3 := congrFun (congrFun h1 i) j
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h3 ⊢
        by_cases hz : Z i j = 0
        · rw [hz, mul_zero, zero_mul]
        · have h4 : (h i : ℂ) = h j := by
            apply mul_right_cancel₀ hz
            rw [h3, mul_comm]
          rw [Complex.ofReal_inj.1 h4, mul_comm]
      have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
      have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
      unfold mlP
      calc _ = U * (Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Z) * Wᴴ := by
            rw [hZ]
            calc _ = U * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Uᴴ *
                  (W * Wᴴ) := by rw [hW2, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = (U * Uᴴ) * W * Matrix.diagonal (fun i => if h i = t then (1 : ℂ) else 0) * Wᴴ := by
            rw [h2, hZ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul]
    rw [hP, mlP, cn, tn, Matrix.diagonal_mul_diagonal, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · rw [hHW, cn, tn, lkD_mul, trace_diagonal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-! ## 2. Traces -/

theorem ml_tr_cyc {a b : ℕ} (M : LkM b b) (P : LkM b a) (B : LkM a a) (Q : LkM a b) :
    (M * (P * B * Q)).trace = (B * (Q * M * P)).trace := by
  calc _ = ((M * P * B) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = ((Q * M * P) * B).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := trace_mul_comm _ _

theorem ml_tr_comm {n : ℕ} (P A S : LkM n n) :
    ((A * S - S * A) * P).trace = (S * (P * A - A * P)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc A S P,
    trace_mul_comm A, Matrix.mul_assoc, Matrix.mul_assoc]

theorem ml_skew_tr {n : ℕ} (G z : LkM n n) (hz : zᴴ = -z) :
    (((1 / 2 : ℂ) • (G - Gᴴ)) * z).trace.re = (G * z).trace.re := by
  have h1 : (Gᴴ * z).trace.re = -(G * z).trace.re := by
    have h2 : (Gᴴ * z)ᴴ = -(z * G) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hz, Matrix.neg_mul]
    have h3 := congrArg (fun Z => (Matrix.trace Z).re) h2
    simp only [trace_conjTranspose, trace_neg, Complex.neg_re, Complex.star_def,
      Complex.conj_re] at h3
    rw [h3, trace_mul_comm z G]
  have h4 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [Matrix.smul_mul, trace_smul, Matrix.sub_mul, trace_sub, h4, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.sub_re, h1]
  ring

theorem ml_skew_half {n : ℕ} (G : LkM n n) :
    ((1 / 2 : ℂ) • (G - Gᴴ))ᴴ = -((1 / 2 : ℂ) • (G - Gᴴ)) := by
  have h4 : Star.star (1 / 2 : ℂ) = 1 / 2 := by
    have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h]
    exact Complex.conj_ofReal _
  rw [conjTranspose_smul, h4, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]

/-- Real functionals on complex matrices are real parts of traces. -/
theorem ml_rep {n : ℕ} (f : (Fin n → Fin n → ℂ) →ₗ[ℝ] ℝ) :
    ∃ G : LkM n n, ∀ z : LkM n n, f z = (G * z).trace.re := by
  refine ⟨Matrix.of fun b a => (f (Pi.single a (Pi.single b 1)) : ℂ) -
    Complex.I * (f (Pi.single a (Pi.single b Complex.I)) : ℂ), fun z => ?_⟩
  have h1 : ∀ (a b : Fin n) (w : ℂ), f (Pi.single a (Pi.single b w)) =
      w.re * f (Pi.single a (Pi.single b 1)) + w.im * f (Pi.single a (Pi.single b Complex.I)) := by
    intro a b w
    have h2 : (Pi.single a (Pi.single b w) : Fin n → Fin n → ℂ) =
        w.re • (Pi.single a (Pi.single b 1) : Fin n → Fin n → ℂ) +
          w.im • (Pi.single a (Pi.single b Complex.I) : Fin n → Fin n → ℂ) := by
      funext i j
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = b
        · subst hj
          simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
          exact (Complex.re_add_im w).symm
        · simp [hj]
      · simp [hi]
    rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h3 : (z : Fin n → Fin n → ℂ) = ∑ a, ∑ b, Pi.single a (Pi.single b (z a b)) := by
    funext i j
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h4 : f z = ∑ a, ∑ b, f (Pi.single a (Pi.single b (z a b))) := by
    conv_lhs => rw [h3]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_sum _ _ _
  rw [h4, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [h1]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

/-! ## 3. Separation -/

/-- The commutator `[Q M Q*, A]`. -/
noncomputable def mlC (A : LkM 6 6) (Q : LkM 6 3) (M : LkM 3 3) : LkM 6 6 :=
  Q * M * Qᴴ * A - A * (Q * M * Qᴴ)

noncomputable def mlW (X Y : LkM 6 3) (d : Fin 3 → ℝ) : LkM 6 6 :=
  (1 / 2 : ℂ) • (Y * lkD d * Xᴴ - (Y * lkD d * Xᴴ)ᴴ)

theorem mlC_skew (A : LkM 6 6) (hA : A.IsHermitian) (Q : LkM 6 3) (M : LkM 3 3) (hM : Mᴴ = M) :
    (mlC A Q M)ᴴ = -mlC A Q M := by
  have h1 : (Q * M * Qᴴ)ᴴ = Q * M * Qᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM, Matrix.mul_assoc]
  unfold mlC
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul A, h1, hA.eq, neg_sub]

theorem mlC_comb (A : LkM 6 6) (Q : LkM 6 3) (M N : LkM 3 3) (a b : ℝ) :
    mlC A Q (mlLc a b M N) = (a : ℂ) • mlC A Q M + (b : ℂ) • mlC A Q N := by
  unfold mlC mlLc
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

theorem mlC_l1 (A W : LkM 6 6) (Q : LkM 6 3) (M N : LkM 3 3) (a b : ℝ) (hab : (a : ℂ) + b = 1) :
    mlC A Q (mlLc a b M N) - W = mlLc a b (mlC A Q M - W) (mlC A Q N - W) := by
  rw [mlC_comb]
  unfold mlLc
  have hW : W = (a : ℂ) • W + (b : ℂ) • W := by rw [← add_smul, hab, one_smul]
  rw [smul_sub, smul_sub]
  conv_lhs => rw [hW]
  abel

theorem mlC_l2 (A W : LkM 6 6) (Q : LkM 6 3) (M N : LkM 3 3) (a b : ℝ) (hab : (a : ℂ) + b = 1) :
    W - mlC A Q (mlLc a b M N) = mlLc a b (W - mlC A Q M) (W - mlC A Q N) := by
  rw [mlC_comb]
  unfold mlLc
  have hW : W = (a : ℂ) • W + (b : ℂ) • W := by rw [← add_smul, hab, one_smul]
  rw [smul_sub, smul_sub]
  conv_lhs => rw [hW]
  abel

theorem ml_csub {α : Type*} [TopologicalSpace α] {m n : ℕ} {f g : α → LkM m n} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => f x - g x :=
  continuous_matrix fun i j => (hf.matrix_elem i j).sub (hg.matrix_elem i j)

theorem mlC_cont (A : LkM 6 6) (Q : LkM 6 3) : Continuous fun M : LkM 3 3 => mlC A Q M := by
  have h : Continuous fun M : LkM 3 3 => Q * M * Qᴴ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact ml_csub (h.matrix_mul continuous_const) (continuous_const.matrix_mul h)

theorem ml_sep (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (d : Fin 3 → ℝ)
    (S1 S2 : Set (Fin 3 → Fin 3 → ℂ)) (c1 : Convex ℝ S1) (c2 : Convex ℝ S2) (k1 : IsCompact S1)
    (k2 : IsCompact S2) (h1 : ∀ M : LkM 3 3, M ∈ S1 → Mᴴ = M) (h2 : ∀ M : LkM 3 3, M ∈ S2 → Mᴴ = M)
    (hdir : ∀ S S' : LkM 6 6, Sᴴ = -S → S'ᴴ = -S' → ∃ M N : LkM 3 3, M ∈ S1 ∧ N ∈ S2 ∧
      (M * (Xᴴ * (A * S - S * A) * X)).trace.re - (N * (Yᴴ * (A * S' - S' * A) * Y)).trace.re +
        (lkD d * (Xᴴ * (S' - S) * Y)).trace.re ≤ 0) :
    ∃ M N : LkM 3 3, M ∈ S1 ∧ N ∈ S2 ∧ mlC A X M = mlW X Y d ∧ mlC A Y N = mlW X Y d := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) →
      (Fin 6 → Fin 6 → ℂ) × (Fin 6 → Fin 6 → ℂ),
      ∀ p, Φ p = (mlC A X p.1 - mlW X Y d, mlW X Y d - mlC A Y p.2) := ⟨_, fun _ => rfl⟩
  have hWs : (mlW X Y d)ᴴ = -mlW X Y d := ml_skew_half _
  have hz : (0 : (Fin 6 → Fin 6 → ℂ) × (Fin 6 → Fin 6 → ℂ)) ∈ Φ '' (S1 ×ˢ S2) := by
    refine zero_mem_of_directional _ ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
      have hab' : (a : ℂ) + b = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
      refine ⟨a • p + b • q, (c1.prod c2) hp hq ha hb hab, ?_⟩
      rw [hΦ, hΦ, hΦ]
      refine Prod.ext ?_ ?_
      · show mlC A X (a • p.1 + b • q.1) - mlW X Y d = _
        rw [ml_lc]
        exact (mlC_l1 A _ X p.1 q.1 a b hab').trans (ml_lc _ _ _ _).symm
      · show mlW X Y d - mlC A Y (a • p.2 + b • q.2) = _
        rw [ml_lc]
        exact (mlC_l2 A _ Y p.2 q.2 a b hab').trans (ml_lc _ _ _ _).symm
    · refine (k1.prod k2).image ?_
      have h : Φ = fun p => (mlC A X p.1 - mlW X Y d, mlW X Y d - mlC A Y p.2) := funext hΦ
      rw [h]
      have a1 : Continuous fun p : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) => mlC A X p.1 :=
        (mlC_cont A X).comp continuous_fst
      have a2 : Continuous fun p : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) => mlC A Y p.2 :=
        (mlC_cont A Y).comp continuous_snd
      exact (ml_csub a1 continuous_const).prodMk (ml_csub continuous_const a2)
    · intro f
      obtain ⟨G1, hG1⟩ := ml_rep (f.toLinearMap ∘ₗ LinearMap.inl ℝ (Fin 6 → Fin 6 → ℂ)
        (Fin 6 → Fin 6 → ℂ))
      obtain ⟨G2, hG2⟩ := ml_rep (f.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin 6 → Fin 6 → ℂ)
        (Fin 6 → Fin 6 → ℂ))
      have hf : ∀ z w : LkM 6 6, f ((z, w) : (Fin 6 → Fin 6 → ℂ) × (Fin 6 → Fin 6 → ℂ)) =
          (G1 * z).trace.re + (G2 * w).trace.re := by
        intro z w
        have h : ∀ z w : Fin 6 → Fin 6 → ℂ, f (z, w) = f (z, 0) + f (0, w) := by
          intro z w
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        exact (h z w).trans (congrArg₂ (· + ·) (hG1 z) (hG2 w))
      obtain ⟨S, hS⟩ : ∃ S, S = (1 / 2 : ℂ) • (G1 - G1ᴴ) := ⟨_, rfl⟩
      obtain ⟨S', hS'⟩ : ∃ S', S' = (1 / 2 : ℂ) • (G2 - G2ᴴ) := ⟨_, rfl⟩
      have sS : Sᴴ = -S := by rw [hS]; exact ml_skew_half _
      have sS' : S'ᴴ = -S' := by rw [hS']; exact ml_skew_half _
      obtain ⟨M, N, hM, hN, hle⟩ := hdir S S' sS sS'
      refine ⟨Φ (M, N), ⟨(M, N), ⟨hM, hN⟩, rfl⟩, ?_⟩
      have w1 := mlC_skew A hA X M (h1 M hM)
      have w2 := mlC_skew A hA Y N (h2 N hN)
      have t1 : (G1 * (mlC A X M - mlW X Y d)).trace.re =
          (S * (mlC A X M - mlW X Y d)).trace.re := by
        rw [hS, ml_skew_tr]
        rw [conjTranspose_sub, w1, hWs]; abel
      have t2 : (G2 * (mlW X Y d - mlC A Y N)).trace.re =
          (S' * (mlW X Y d - mlC A Y N)).trace.re := by
        rw [hS', ml_skew_tr]
        rw [conjTranspose_sub, w2, hWs]; abel
      have t3 : ∀ Z : LkM 6 6, Zᴴ = -Z → (Z * (Y * lkD d * Xᴴ)).trace.re =
          (Z * mlW X Y d).trace.re := by
        intro Z hZ
        rw [trace_mul_comm Z, trace_mul_comm Z, mlW, ml_skew_tr _ _ hZ]
      rw [ml_tr_cyc M Xᴴ _ X, ml_tr_cyc N Yᴴ _ Y, ml_tr_cyc (lkD d) Xᴴ _ Y, ml_tr_comm, ml_tr_comm, Matrix.sub_mul, trace_sub,
        Complex.sub_re, t3 S sS, t3 S' sS'] at hle
      rw [hΦ]
      refine (hf _ _).trans_le ?_
      rw [t1, t2, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re,
        Complex.sub_re]
      unfold mlC
      linarith
  obtain ⟨⟨M, N⟩, ⟨hM, hN⟩, h0⟩ := hz
  rw [hΦ] at h0
  exact ⟨M, N, hM, hN, sub_eq_zero.1 (congrArg Prod.fst h0),
    (sub_eq_zero.1 (congrArg Prod.snd h0)).symm⟩

/-! ## 4. The equations (E) -/

theorem mlW_mid (X Y : LkM 6 3) (d c g : Fin 3 → ℝ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hYX : Yᴴ * X = lkD c) (hg : ∀ l, c l * g l = d l * (1 - c l ^ 2) / 2) :
    Yᴴ * mlW X Y d * X = lkD c * lkD g := by
  have h1 : (Y * lkD d * Xᴴ)ᴴ = X * lkD d * Yᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, lkD_star,
      Matrix.mul_assoc]
  have h2 : Yᴴ * mlW X Y d * X = (1 / 2 : ℂ) • (lkD d - lkD c * lkD d * lkD c) := by
    unfold mlW
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 2
    · calc _ = (Yᴴ * Y) * lkD d * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hX, hY, Matrix.one_mul, Matrix.mul_one]
    · rw [← hYX]; simp only [Matrix.mul_assoc]
  rw [h2, lkD_mul, lkD_mul, lkD_mul]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.sub_apply, lkD_app, lkD_app, lkD_app, hg, smul_eq_mul]
    push_cast
    ring
  · rw [Matrix.smul_apply, Matrix.sub_apply, lkD_ne _ hij, lkD_ne _ hij, lkD_ne _ hij, sub_zero,
      smul_zero]

theorem ml_eqX (A : LkM 6 6) (X Y : LkM 6 3) (M : LkM 3 3) (d c g : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (hYX : Yᴴ * X = lkD c) (hg : ∀ l, c l * g l = d l * (1 - c l ^ 2) / 2)
    (hM : M * (Xᴴ * A * X) = Xᴴ * A * X * M) (h : mlC A X M = mlW X Y d) :
    Yᴴ * A * X * M = lkD c * (Xᴴ * A * X * M - lkD g) := by
  have h1 := mlW_mid X Y d c g hX hY hYX hg
  have h2 : Yᴴ * mlC A X M * X = lkD c * (M * (Xᴴ * A * X)) - Yᴴ * A * X * M := by
    unfold mlC
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hYX]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc _ = Yᴴ * A * X * M * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hX, Matrix.mul_one]
  rw [h, h1, hM] at h2
  rw [Matrix.mul_sub, h2]
  abel

theorem ml_eqY (A : LkM 6 6) (X Y : LkM 6 3) (N : LkM 3 3) (d c g : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (hYX : Yᴴ * X = lkD c) (hg : ∀ l, c l * g l = d l * (1 - c l ^ 2) / 2)
    (hN : N * (Yᴴ * A * Y) = Yᴴ * A * Y * N) (h : mlC A Y N = mlW X Y d) :
    N * (Yᴴ * A * X) = (N * (Yᴴ * A * Y) + lkD g) * lkD c := by
  have h1 := mlW_mid X Y d c g hX hY hYX hg
  have h2 : Yᴴ * mlC A Y N * X = N * (Yᴴ * A * X) - Yᴴ * A * Y * N * lkD c := by
    unfold mlC
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hYX]
    congr 1
    · calc _ = (Yᴴ * Y) * (N * (Yᴴ * A * X)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hY, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  have h3 : lkD c * lkD g = lkD g * lkD c := by
    rw [lkD_mul, lkD_mul]; simp only [mul_comm]
  rw [h, h1, h3, ← hN] at h2
  rw [Matrix.add_mul, h2]
  abel

end OMA.S_g_knyazev_argentati_sine.K3
