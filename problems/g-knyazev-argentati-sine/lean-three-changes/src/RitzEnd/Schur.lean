import RitzEnd.Forms

/-! The tail identities, reflections and Lemma 1. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ## The tail identities (formula (1)) -/

def tailv {k : ℕ} (r : Fin k) (x : Fin k → ℂ) : Fin k → ℂ := fun i => if r < i then x i else 0

theorem zHead_eq {k : ℕ} (c : Fin k → ℝ) (hk : 0 < k) : zHead c = z (c ⟨0, hk⟩) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [zHead, List.ofFn_succ]

theorem z_eq_head_sub {k : ℕ} (c : Fin k → ℝ) (i : Fin k) :
    z (c i) = zHead c - ∑ r, if r < i then gap c r else 0 := by
  have key : ∀ n (hn : n < k), z (c ⟨n, hn⟩) =
      zHead c - ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < n), gap c r := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [zHead_eq c hn]
      simp
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      have hs : Finset.univ.filter (fun r : Fin k => r.val < n + 1) =
          insert ⟨n, hn'⟩ (Finset.univ.filter fun r : Fin k => r.val < n) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hs, Finset.sum_insert (by simp), gap, dif_pos hn]
      have := ih hn'
      linarith
  rw [← Finset.sum_filter]
  exact key i.val i.isLt

theorem form_classKernel {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (x : Fin k → ℂ) :
    form (classKernel A c Δ) x =
      zHead c * nsq (Aᴴ *ᵥ x) - ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r x) := by
  let Q : Fin k → Mat k k := fun r => Matrix.diagonal fun i => if r < i then 1 else 0
  have hQ : ∀ r, Q r *ᵥ x = tailv r x := by
    intro r
    funext i
    simp [Q, tailv, Matrix.mulVec_diagonal]
  have hQh : ∀ r, (Q r)ᴴ = Q r := by
    intro r
    simp only [Q, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split <;> simp
  have hK : classKernel A c Δ = ((zHead c : ℝ) : ℂ) • (Aᴴᴴ * Aᴴ) -
      ∑ r, (Q r)ᴴ * (Aᴴᴴ * Δ r * Aᴴ) * Q r := by
    ext i j
    have h1 : classKernel A c Δ i j =
        (zHead c : ℂ) * (A * Aᴴ) i j -
          ∑ r ∈ Finset.univ.filter (fun r => r < min i j), (A * Δ r * Aᴴ) i j := by
      change (A * truncLevel c Δ (min i j) * Aᴴ) i j = _
      rw [truncLevel, realScale, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
    rw [h1]
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sum_apply, hQh]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, lt_min_iff]
    by_cases hi : r < i <;> by_cases hj : r < j <;> simp [hi, hj]
  rw [hK, form_sub, form_smul, form_gram, form_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [form_sandwich, form_sandwich, hQ]

theorem form_zDiag {k : ℕ} (c : Fin k → ℝ) (x : Fin k → ℂ) :
    ∑ i, z (c i) * ‖x i‖ ^ 2 = zHead c * nsq x - ∑ r, gap c r * nsq (tailv r x) := by
  have h : ∀ r, gap c r * nsq (tailv r x) =
      ∑ i, (if r < i then gap c r else 0) * ‖x i‖ ^ 2 := by
    intro r
    rw [nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r < i <;> simp [tailv, hi]
  simp only [h]
  rw [Finset.sum_comm, nsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z_eq_head_sub c i, sub_mul, Finset.sum_mul]

theorem class_le_gap {k p : ℕ} {c : Fin k → ℝ} {Δ : Fin k → Mat p p} (h : Class c Δ) (r : Fin k)
    (v : Fin p → ℂ) : form (Δ r) v ≤ gap c r * nsq v := by
  have h2 := form_psd (h r).2 v
  rw [form_sub, realScale, form_smul, form_one] at h2
  linarith

/-! ## Reflections -/

theorem form_reflect {k p : ℕ} (A : Mat k p) (x : Fin k → ℂ) :
    form (reflect A) x = nsq x - 2 * nsq (Aᴴ *ᵥ x) := by
  have h : reflect A = 1 - ((2 : ℝ) : ℂ) • (Aᴴᴴ * Aᴴ) := by
    rw [reflect, projector, Matrix.conjTranspose_conjTranspose, Complex.ofReal_ofNat, two_smul,
      two_mul]
  rw [h, form_sub, form_one, form_smul, form_gram]

theorem reflect_herm {k p : ℕ} (A : Mat k p) : (reflect A).IsHermitian := by
  have h : reflect A = 1 - (A * Aᴴ + A * Aᴴ) := by
    rw [reflect, projector, two_mul]
  have hP : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  rw [h]
  exact Matrix.isHermitian_one.sub (hP.add hP)

theorem reflect_sq {k p : ℕ} (A : Mat k p) (hA : Aᴴ * A = 1) : reflect A * reflect A = 1 := by
  have hP : A * Aᴴ * (A * Aᴴ) = A * Aᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
  have h : reflect A = 1 - (A * Aᴴ + A * Aᴴ) := by
    rw [reflect, projector, two_mul]
  rw [h]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
    Matrix.mul_add, hP]
  abel

/-- A test space cut out by `n` linear conditions gives a lower bound for the index. -/
theorem le_formIndex_of_conditions {ι η : Type*} [Fintype ι] [Fintype η]
    {F : (ι → ℂ) → ℝ} (φ : (ι → ℂ) →ₗ[ℂ] (η → ℂ))
    (h : ∀ x, φ x = 0 → x ≠ 0 → 0 < F x) :
    Fintype.card ι - Fintype.card η ≤ formIndex F := by
  have h1 := dim_le_formIndex (F := F) (LinearMap.ker φ)
    (fun x hx hx0 => h x (LinearMap.mem_ker.1 hx) hx0)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_le (LinearMap.range φ)
  rw [Module.finrank_pi] at h2 h3
  omega

theorem reflect_index {k p : ℕ} (A : Mat k p) (hA : Aᴴ * A = 1) (hp : p ≤ k) :
    formIndex (form (reflect A)) = k - p ∧ formIndex (form (-reflect A)) = p := by
  have h1 : k - p ≤ formIndex (form (reflect A)) := by
    have h := le_formIndex_of_conditions (F := form (reflect A)) (Aᴴ).mulVecLin (fun x hx hx0 => by
      have hx' : Aᴴ *ᵥ x = 0 := hx
      rw [form_reflect, hx']
      have := nsq_pos hx0
      simpa [nsq] using this)
    simpa using h
  have h2 : p ≤ formIndex (form (-reflect A)) := by
    have hinj : Function.Injective A.mulVecLin := by
      intro x y h
      have h' := congrArg (fun v => Aᴴ *ᵥ v) h
      simpa [Matrix.mulVec_mulVec, hA] using h'
    have h := card_le_formIndex_of_injective (F := form (-reflect A)) A.mulVecLin hinj
      (fun v hv => by
        change 0 < form (-reflect A) (A *ᵥ v)
        rw [form_neg, form_reflect, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec,
          isometry_nsq A hA]
        have := nsq_pos hv
        linarith)
    simpa using h
  have h3 := formIndex_pos_neg (reflect A) (reflect_herm A) 0 le_rfl
  have e1 : (fun x => 1 * form (reflect A) x - 0 * nsq x) = form (reflect A) := by
    funext x; ring
  have e2 : (fun x => (-1) * form (reflect A) x - 0 * nsq x) = form (-reflect A) := by
    funext x; rw [form_neg]; ring
  rw [e1, e2, Fintype.card_fin] at h3
  omega

/-! ## Lemma 1 -/

theorem diag_herm {k : ℕ} (c : Fin k → ℝ) : (diag c).IsHermitian := by
  unfold diag Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem diag_mul_diag {k : ℕ} (a b : Fin k → ℝ) : diag a * diag b = diag fun i => a i * b i := by
  simp [diag, Matrix.diagonal_mul_diagonal]

theorem diag_one {k : ℕ} : diag (fun _ : Fin k => (1 : ℝ)) = 1 := by
  simp [diag]

theorem diag_inv {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, c i ≠ 0) :
    diag c * diag (fun i => (c i)⁻¹) = 1 ∧ diag (fun i => (c i)⁻¹) * diag c = 1 := by
  constructor <;> rw [diag_mul_diag, ← diag_one] <;> congr 1 <;> funext i
  · exact mul_inv_cancel₀ (hc i)
  · exact inv_mul_cancel₀ (hc i)

theorem classKernel_herm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (hΔ : Class c Δ) : (classKernel A c Δ).IsHermitian := by
  have hT : ∀ j, (truncLevel c Δ j).IsHermitian := by
    intro j
    unfold truncLevel
    refine Matrix.IsHermitian.sub ?_ ?_
    · simp [realScale, Matrix.IsHermitian, Matrix.conjTranspose_smul]
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hΔ i).1.isHermitian.eq
  refine Matrix.IsHermitian.ext fun i j => ?_
  have h := (Matrix.isHermitian_mul_mul_conjTranspose A (hT (min i j))).apply i j
  change star ((A * truncLevel c Δ (min j i) * Aᴴ) j i) =
    (A * truncLevel c Δ (min i j) * Aᴴ) i j
  rw [min_comm j i]
  exact h

theorem classPivot_herm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (hΔ : Class c Δ) : (classPivot A c Δ).IsHermitian := by
  have h : classPivot A c Δ = 1 - ((diag c)ᴴ * classKernel A c Δ * diag c +
      (diag c)ᴴ * classKernel A c Δ * diag c) := by
    rw [classPivot, two_mul, (diag_herm c).eq]
  have hE := Matrix.isHermitian_conjTranspose_mul_mul (diag c) (classKernel_herm A c Δ hΔ)
  rw [h]
  exact Matrix.isHermitian_one.sub (hE.add hE)

theorem form_classPivot {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (x : Fin k → ℂ) :
    form (classPivot A c Δ) x = nsq x - 2 * form (classKernel A c Δ) (diag c *ᵥ x) := by
  have h : classPivot A c Δ = 1 - ((2 : ℝ) : ℂ) •
      ((diag c)ᴴ * classKernel A c Δ * diag c) := by
    rw [classPivot, Complex.ofReal_ofNat, two_smul, two_mul, (diag_herm c).eq]
  rw [h, form_sub, form_one, form_smul, form_sandwich]

theorem lemma1ClassInertia : Lemma1ClassInertia := by
  intro d k p X Y A c Δ hG hΔ
  obtain ⟨_, hpk, _, hA, _, _, hc⟩ := hG
  have hA' : Aᴴ * A = 1 := hA
  have hc0 : ∀ i, c i ≠ 0 := fun i => (hc i).1.ne'
  let C := diag c
  let CI := diag fun i => (c i)⁻¹
  have hCC := diag_inv c hc0
  have hCinj : Function.Injective C.mulVecLin := by
    intro x y h
    have h' := congrArg (fun v => CI *ᵥ v) h
    simpa [C, CI, Matrix.mulVec_mulVec, hCC.2] using h'
  let B := classPivot A c Δ
  have hB : B.IsHermitian := classPivot_herm A c Δ hΔ
  obtain ⟨U, w, hU₁, hU₂, hd⟩ := herm_diag B hB
  have htest : ∀ θ : ℝ, θ < 1 →
      k - p ≤ formIndex (fun x => 1 * form B x - θ * nsq x) ∧
      p ≤ formIndex (fun x => (-1) * form B x - θ * nsq x) := by
    intro θ hi
    have hpos : k - p ≤ formIndex (fun x => 1 * form B x - θ * nsq x) := by
      have h := le_formIndex_of_conditions
        (F := fun x => 1 * form B x - θ * nsq x) ((Aᴴ * C).mulVecLin) (fun x hx hx0 => by
          have hu : Aᴴ *ᵥ (C *ᵥ x) = 0 := by
            rw [Matrix.mulVec_mulVec]; exact hx
          have hG0 : form (classKernel A c Δ) (C *ᵥ x) ≤ 0 := by
            rw [form_classKernel, hu]
            have : 0 ≤ ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r (C *ᵥ x)) :=
              Finset.sum_nonneg fun r _ => form_psd (hΔ r).1 _
            simp only [nsq, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_sub,
              Left.neg_nonpos_iff]
            exact this
          have h1 := form_classPivot A c Δ x
          change 0 < 1 * form B x - θ * nsq x
          have h2 := mul_pos (sub_pos.2 hi) (nsq_pos hx0)
          change form B x = _ at h1
          change form (classKernel A c Δ) (diag c *ᵥ x) ≤ 0 at hG0
          nlinarith)
      simpa using h
    have hneg : p ≤ formIndex (fun x => (-1) * form B x - θ * nsq x) := by
      let e : (Fin p → ℂ) →ₗ[ℂ] (Fin k → ℂ) := (CI * A).mulVecLin
      have he : ∀ v, C *ᵥ e v = A *ᵥ v := by
        intro v
        change C *ᵥ ((CI * A) *ᵥ v) = _
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCC.1, Matrix.one_mul]
      have hinj : Function.Injective e := by
        intro x y h
        have h' := congrArg (fun v => Aᴴ *ᵥ (C *ᵥ v)) h
        simpa [he, Matrix.mulVec_mulVec, hA'] using h'
      have h := card_le_formIndex_of_injective
        (F := fun x => (-1) * form B x - θ * nsq x) e hinj (fun v hv => by
          have hx0 : e v ≠ 0 := fun h => hv (hinj (by rw [h, map_zero]))
          have hZ : ∑ j, z (c j) * ‖(A *ᵥ v) j‖ ^ 2 = nsq (e v) := by
            rw [← he v]
            refine Finset.sum_congr rfl fun j _ => ?_
            change z (c j) * ‖(diag c *ᵥ e v) j‖ ^ 2 = _
            rw [diag, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, mul_pow,
              Real.norm_eq_abs, sq_abs, z]
            field_simp [hc0 j]
          have hGZ : nsq (e v) ≤ form (classKernel A c Δ) (A *ᵥ v) := by
            have hu : Aᴴ *ᵥ (A *ᵥ v) = v := by
              rw [Matrix.mulVec_mulVec, hA', Matrix.one_mulVec]
            have hnv := isometry_nsq A hA' v
            have hsum : ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r (A *ᵥ v)) ≤
                ∑ r, gap c r * nsq (tailv r (A *ᵥ v)) := by
              refine Finset.sum_le_sum fun r _ => (class_le_gap hΔ r _).trans ?_
              have hg : 0 ≤ gap c r := by
                have h := form_psd (hΔ r).1
                have h2 := (hΔ r).2
                have hp0 : 0 < p := by omega
                have h3 := class_le_gap hΔ r (Pi.single ⟨0, hp0⟩ 1)
                have h4 := h (Pi.single ⟨0, hp0⟩ 1)
                have h5 : 0 < nsq (Pi.single (⟨0, hp0⟩ : Fin p) (1 : ℂ)) :=
                  nsq_pos (by simp)
                exact nonneg_of_mul_nonneg_left (h4.trans h3) h5
              exact mul_le_mul_of_nonneg_left (isometry_adjoint_le A hA' _) hg
            rw [← hZ, form_classKernel, hu, form_zDiag, hnv]
            linarith
          have h1 := form_classPivot A c Δ (e v)
          change form B (e v) = _ - 2 * form (classKernel A c Δ) (C *ᵥ e v) at h1
          rw [he] at h1
          have h2 := mul_pos (sub_pos.2 hi) (nsq_pos hx0)
          nlinarith)
      simpa using h
    exact ⟨hpos, hneg⟩
  have hw : ∀ i, 1 ≤ |w i| := by
    intro i
    by_contra! hi
    have hθ0 : 0 ≤ |w i| := abs_nonneg _
    obtain ⟨hpos, hneg⟩ := htest _ hi
    have htot := formIndex_pos_neg B hB _ hθ0
    rw [formIndex_of_diag hU₁ hU₂ hd, formIndex_of_diag hU₁ hU₂ hd] at htot
    rw [formIndex_of_diag hU₁ hU₂ hd] at hpos hneg
    rw [Fintype.card_subtype] at hpos hneg htot
    rw [Fintype.card_subtype, Fintype.card_fin] at htot
    have hdis : Disjoint (Finset.univ.filter fun j => 0 < 1 * w j - |w i|)
        (Finset.univ.filter fun j => 0 < -1 * w j - |w i|) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun j => 0 < 1 * w j - |w i|) ∪
        (Finset.univ.filter fun j => 0 < -1 * w j - |w i|) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin]
      omega
    have hmem := Finset.mem_univ i
    rw [← hunion, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hmem
    rcases hmem with h | h
    · have := le_abs_self (w i); linarith [h.2]
    · have := neg_le_abs (w i); linarith [h.2]
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h
    have := hw i
    rw [h, abs_zero] at this
    linarith
  let N : Mat k k := U * Matrix.diagonal (fun i => (((w i)⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hN : N.IsHermitian := by
    have hD : (Matrix.diagonal fun i => (((w i)⁻¹ : ℝ) : ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp
    exact Matrix.isHermitian_mul_mul_conjTranspose U hD
  have hmul : ∀ a b : Fin k → ℝ, (∀ i, a i * b i = 1) →
      (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ) = 1 := by
    intro a b hab
    have h1 : Matrix.diagonal (fun i => (a i : ℂ)) * Matrix.diagonal (fun i => (b i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, hab, Complex.ofReal_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), h1, Matrix.one_mul, hU₂]
  have hBN : B * N = 1 := by
    rw [hd]
    exact hmul w _ fun i => mul_inv_cancel₀ (hw0 i)
  have hNB : N * B = 1 := by
    rw [hd]
    exact hmul _ w fun i => inv_mul_cancel₀ (hw0 i)
  refine ⟨N, hN, ⟨hBN, hNB⟩, ?_, ?_⟩
  · intro i
    have hle : ∀ j, |(w j)⁻¹| ≤ 1 := fun j => by
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ (hw j)
    obtain ⟨V, ev, hev, hV₁, hV₂, hdN⟩ := eigs_diag N hN
    have hcount : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        formIndex (fun x => s * form N x - 1 * nsq x) = 0 := by
      intro s hs
      rw [formIndex_of_diag (H := N) hU₁ hU₂ rfl, Fintype.card_eq_zero_iff]
      refine ⟨fun j => ?_⟩
      have h1 := j.2
      have h2 := abs_le.1 (hle j.1)
      rcases hs with rfl | rfl <;> linarith [h2.1, h2.2]
    have hb : ∀ j, |ev j| ≤ 1 := by
      intro j
      have h1 := hcount 1 (Or.inl rfl)
      have h2 := hcount (-1) (Or.inr rfl)
      rw [formIndex_of_diag hV₁ hV₂ hdN, Fintype.card_eq_zero_iff] at h1 h2
      rw [abs_le]
      constructor
      · by_contra! h
        exact h2.elim ⟨j, by linarith⟩
      · by_contra! h
        exact h1.elim ⟨j, by linarith⟩
    rw [hev, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact hb _
  · have hpos : formIndex (form N) = formIndex (form B) := by
      have h : form B = fun x => form N (B *ᵥ x) := by
        funext x
        rw [← form_sandwich, hB.eq, hBN, Matrix.one_mul]
      rw [h]
      exact (formIndex_comp_equiv (form N) (matrixEquiv B N hBN hNB)).symm
    have hneg : formIndex (form (-N)) = formIndex (form (-B)) := by
      have h : form (-B) = fun x => form (-N) (B *ᵥ x) := by
        funext x
        rw [← form_sandwich, hB.eq, Matrix.mul_neg, hBN, Matrix.neg_mul, Matrix.one_mul]
      rw [h]
      exact (formIndex_comp_equiv (form (-N)) (matrixEquiv B N hBN hNB)).symm
    obtain ⟨h1, h2⟩ := htest 0 one_pos
    have h3 := formIndex_pos_neg B hB 0 le_rfl
    have e1 : (fun x => 1 * form B x - 0 * nsq x) = form B := by
      funext x; ring
    have e2 : (fun x => (-1) * form B x - 0 * nsq x) = form (-B) := by
      funext x; rw [form_neg]; ring
    rw [e1] at h1 h3
    rw [e2] at h2 h3
    rw [Fintype.card_fin] at h3
    unfold IndexSplit
    rw [above_eigs_zero, above_neg_eigs_zero, hpos, hneg]
    omega

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
