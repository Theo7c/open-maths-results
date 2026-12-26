/- On every line through the base point, the parameters `t` at which the reduced pencil has a
root on one of the rays `ℝ e^{iθ}`, `θ ∈ Z`, form a null set when `Z ⊆ (0,π)` is null. -/
import B301Angle.Curve
import B301Angle.Base

open MeasureTheory Set Filter Topology Polynomial Matrix

namespace B301Angle

/-- Complex form of a real matrix. -/
noncomputable abbrev toC {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  G.map (algebraMap ℝ ℂ)

lemma redDet_conj {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (z : ℂ) :
    redDet (toC G) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (redDet (toC G) z) := by
  rw [map_redDet]
  congr 1
  ext i j
  simp

lemma circ_ne_one {θ : ℝ} (h : θ ∈ Ioo 0 Real.pi) : circ θ ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : (θ : ℂ) = n * Real.pi := by
    have hI : (2 * Complex.I) ≠ 0 := by simp
    apply mul_right_cancel₀ hI
    linear_combination hn
  have h3 : θ = n * Real.pi := by exact_mod_cast h2
  have hpi := Real.pi_pos
  rw [h3] at h
  have h4 : (0 : ℝ) < n := by
    by_contra hc
    exact absurd h.1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hpi.le))
  have h5 : (n : ℝ) < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hpi.le
    linarith [h.2]
  have h6 : (0 : ℤ) < n := by exact_mod_cast h4
  have h7 : n < (1 : ℤ) := by exact_mod_cast h5
  omega

lemma norm_circ (θ : ℝ) : ‖circ θ‖ = 1 := by
  have : circ θ = Complex.exp ((2 * θ : ℝ) * Complex.I) := by simp [circ]
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- The resultant that eliminates the root: it vanishes at `(w,t)` when the pencil at `t` has
two roots with ratio `w`. -/
noncomputable def lineCols {m : ℕ} (p u : Fin (m + 1) → Fin (m + 1) → ℝ) :
    Fin (m + 1) → Fin (m + 1) → ℂ[X][X] :=
  fun i k => C (C (p i k : ℂ)) + X * C (C (u i k : ℂ))

noncomputable def elim {m : ℕ} (p u : Fin (m + 1) → Fin (m + 1) → ℝ) : ℂ[X][X] :=
  resultant (redComp (gr (lineCols p u)) 1) (redComp (gr (lineCols p u)) (C X)) m m

lemma elim_eval {m : ℕ} (p u : Fin (m + 1) → Fin (m + 1) → ℝ) (w : ℂ) (t : ℝ) :
    (elim p u).evalEval w (t : ℂ) =
      resultant (redComp (toC (gr fun i k => p i k + t * u i k)) 1)
        (redComp (toC (gr fun i k => p i k + t * u i k)) w) m m := by
  have hG : (gr (lineCols p u)).map (evalEvalRingHom w (t : ℂ)) =
      toC (gr fun i k => p i k + t * u i k) := by
    rw [toC, gr_map, gr_map]
    congr 1
    funext i k
    simp [lineCols]
    ring
  have h := resultant_map_map (redComp (gr (lineCols p u)) 1)
    (redComp (gr (lineCols p u)) (C X)) m m (evalEvalRingHom w (t : ℂ))
  rw [map_redComp, map_redComp, hG, map_one] at h
  have hw : evalEvalRingHom w (t : ℂ) (C X) = w := by simp
  rw [hw] at h
  exact h.symm

lemma elim_eval_of_eq {m : ℕ} (p u : Fin (m + 1) → Fin (m + 1) → ℝ) (w : ℂ) (t : ℝ)
    {x : Fin (m + 1) → Fin (m + 1) → ℝ} (hx : (fun i k => p i k + t * u i k) = x) :
    (elim p u).evalEval w (t : ℂ) =
      resultant (redComp (toC (gr x)) 1) (redComp (toC (gr x)) w) m m := by
  subst hx
  exact elim_eval p u w t

theorem line_null {m : ℕ} (hm : m ≠ 0) {p : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hp0 : redDet (gr p) 0 ≠ 0) {f : Fin m → ℝ} (hf : Function.Injective fun i => |f i|)
    (hfr : ∀ i, redDet (gr p) (f i) = 0) (u : Fin (m + 1) → Fin (m + 1) → ℝ) {Z : Set ℝ}
    (hZ : volume Z = 0) (hZπ : Z ⊆ Ioo 0 Real.pi) :
    volume {t : ℝ | ∃ θ ∈ Z, ∃ r : ℝ, redDet (toC (gr fun i k => p i k + t * u i k))
      (r * Complex.exp (θ * Complex.I)) = 0} = 0 := by
  have hreal : ∀ y : ℝ, redDet (toC (gr p)) (y : ℂ) = ((redDet (gr p) y : ℝ) : ℂ) :=
    fun y => (map_redDet (algebraMap ℝ ℂ) (gr p) y).symm
  have h0 : redDet (toC (gr p)) 0 ≠ 0 := by
    have := hreal 0
    rw [Complex.ofReal_zero] at this
    rw [this]
    exact Complex.ofReal_ne_zero.2 hp0
  have hroot : ∀ i, redDet (toC (gr p)) (f i : ℂ) = 0 := fun i => by
    rw [hreal, hfr, Complex.ofReal_zero]
  have hfi : Function.Injective fun i => (f i : ℂ) := fun i j hij =>
    hf (by simp only [Complex.ofReal_injective hij])
  have hz0 : ∀ w, (redComp (toC (gr p)) w).eval 0 ≠ 0 := fun w => by
    rwa [eval_redComp, mul_zero]
  have hall : ∀ z, redDet (toC (gr p)) z = 0 → ∃ i, z = f i := fun z hz =>
    mem_roots_of_eval (hz0 1) (natDegree_redComp_le _ _) hfi
      (fun i => by rw [eval_redComp, one_mul]; exact hroot i)
      (by rw [eval_redComp, one_mul]; exact hz)
  have hdeg : ∀ w : ℂ, w ≠ 0 → (redComp (toC (gr p)) w).natDegree = m := fun w hw =>
    natDegree_eq_of_roots (hz0 w) (natDegree_redComp_le _ _) (ρ := fun i => w⁻¹ * f i)
      (fun i j hij => hfi (mul_left_cancel₀ (inv_ne_zero hw) hij))
      (fun i => by rw [eval_redComp, mul_inv_cancel_left₀ hw]; exact hroot i)
  have hR : ∀ θ ∈ Z, (elim p u).map (evalRingHom (circ θ)) ≠ 0 := by
    intro θ hθ hzero
    have hw1 := circ_ne_one (hZπ hθ)
    have hw0 : circ θ ≠ 0 := Complex.exp_ne_zero _
    have h1 : (elim p u).evalEval (circ θ) ((0 : ℝ) : ℂ) = 0 := by
      rw [← map_evalRingHom_eval, hzero, eval_zero]
    have hx0 : (fun i k => p i k + (0 : ℝ) * u i k) = p := by
      funext i k
      change p i k + (0 : ℝ) * u i k = p i k
      rw [zero_mul, add_zero]
    have h1 := (elim_eval_of_eq p u (circ θ) 0 hx0).symm.trans h1
    have hco : IsCoprime (redComp (toC (gr p)) 1) (redComp (toC (gr p)) (circ θ)) := by
      rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
      intro a
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      rw [coe_aeval_eq_eval, eval_redComp] at ha hb
      rw [one_mul] at ha
      obtain ⟨i, hi⟩ := hall _ ha
      obtain ⟨j, hj⟩ := hall _ hb
      have hn : |f i| = |f j| := by
        have h2 := congrArg norm hj
        rw [norm_mul, norm_circ, one_mul, hi, Complex.norm_real, Complex.norm_real] at h2
        exact h2
      have hij : i = j := hf hn
      rw [← hij, ← hi] at hj
      have ha0 : a ≠ 0 := by rintro rfl; exact h0 ha
      exact hw1 (mul_right_cancel₀ ha0 (by rw [hj, one_mul]))
    have h2 := resultant_ne_zero _ _ hco
    rw [hdeg 1 one_ne_zero, hdeg _ hw0] at h2
    exact h2 h1
  refine measure_mono_null ?_ (null_of_elimination (elim p u) hZ hR)
  rintro t ⟨θ, hθ, r, hr⟩
  refine ⟨θ, hθ, ?_⟩
  rw [elim_eval]
  set G := gr fun i k => p i k + t * u i k
  set z : ℂ := r * Complex.exp (θ * Complex.I) with hz
  have hconj : circ θ * (starRingEnd ℂ) z = z := by
    have h1 : (starRingEnd ℂ) z = r * Complex.exp (-(θ * Complex.I)) := by
      rw [hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    rw [h1, hz, circ, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (redComp (toC G) 1)
    (redComp (toC G) (circ θ)) (natDegree_redComp_le _ _) (natDegree_redComp_le _ _)
    (Or.inl hm)
  have h2 := congrArg (eval ((starRingEnd ℂ) z)) hab
  rw [eval_add, eval_mul, eval_mul, eval_redComp, eval_redComp, one_mul, hconj, redDet_conj, hr,
    map_zero, zero_mul, zero_mul, add_zero, eval_C] at h2
  exact h2.symm

end B301Angle

#print axioms B301Angle.line_null
