/-
R = `../uniform-power-rate-20261227.md` (public: `uniform-power-rate.md`), section 6, "Blocks".
The product of blocks close to diagonal ones, with one entry 1 and the others at most `θ < 1`.
The paper treats few blocks by telescoping and many blocks by a spectral projection; here one
induction covers any number of blocks and no spectral projection is used.  Deterministic.
-/
import Mathlib
import PowerDiff

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Projection on the coordinate `i₀`. -/
def pOne (i₀ : Fin d) : Mat := diagonal fun i => if i = i₀ then 1 else 0

/-- Projection on the other coordinates. -/
def pRest (i₀ : Fin d) : Mat := diagonal fun i => if i = i₀ then 0 else 1

lemma pOne_add (i₀ : Fin d) : pOne i₀ + pRest i₀ = 1 := by
  rw [pOne, pRest, diagonal_add, ← diagonal_one]
  congr 1; ext i; split_ifs <;> simp

lemma pOne_mul_self (i₀ : Fin d) : pOne i₀ * pOne i₀ = pOne i₀ := by
  rw [pOne, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

lemma pRest_mul_self (i₀ : Fin d) : pRest i₀ * pRest i₀ = pRest i₀ := by
  rw [pRest, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

lemma norm_diag_le {v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) :
    ‖(diagonal v : Mat)‖ ≤ c := by
  rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hc).2 h

lemma norm_pOne_le (i₀ : Fin d) : ‖pOne i₀‖ ≤ 1 :=
  norm_diag_le zero_le_one fun i => by split_ifs <;> simp

lemma norm_pRest_le (i₀ : Fin d) : ‖pRest i₀‖ ≤ 1 :=
  norm_diag_le zero_le_one fun i => by split_ifs <;> simp

lemma pOne_sandwich (i₀ : Fin d) (Q : Mat) : pOne i₀ * Q * pOne i₀ = Q i₀ i₀ • pOne i₀ := by
  ext i j
  simp only [pOne, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj]
  exact fun h => absurd h.symm hj

lemma trace_pOne (i₀ : Fin d) : (pOne i₀).trace = 1 := by simp [pOne, trace]

lemma fro_pOne (i₀ : Fin d) : fro (pOne i₀) = 1 := by
  rw [fro, frobSq_eq_trace, pOne, diagonal_transpose, ← pOne, pOne_mul_self, trace_pOne,
    Real.sqrt_one]

lemma split_mul (i₀ : Fin d) (P V Q R : Mat) :
    P * (V * Q) * R = P * V * pOne i₀ * (pOne i₀ * Q * R)
      + P * V * pRest i₀ * (pRest i₀ * Q * R) := by
  have h1 : P * V * pOne i₀ * (pOne i₀ * Q * R) = P * V * (pOne i₀ * pOne i₀) * (Q * R) := by
    simp only [Matrix.mul_assoc]
  have h2 : P * V * pRest i₀ * (pRest i₀ * Q * R) = P * V * (pRest i₀ * pRest i₀) * (Q * R) := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, pOne_mul_self, pRest_mul_self, ← Matrix.add_mul, ← Matrix.mul_add, pOne_add,
    Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- `Q` is `x (e e* + D')` up to relative errors: `ρ` in the first row and column, `η` (trace
norm) in the rest. `D` is the diagonal reference. -/
structure NearDiag (i₀ : Fin d) (ρ η : ℝ) (Q D : Mat) : Prop where
  pos : 0 < Q i₀ i₀
  col : fro (pRest i₀ * Q * pOne i₀) ≤ ρ * Q i₀ i₀
  row : fro (pOne i₀ * Q * pRest i₀) ≤ ρ * Q i₀ i₀
  rest : TrBd (pRest i₀ * Q * pRest i₀ - Q i₀ i₀ • (pRest i₀ * D * pRest i₀)) (η * Q i₀ i₀)

/-- One more block. -/
lemma NearDiag.step {i₀ : Fin d} {ρ η δ θ τ : ℝ} {Q V G : Mat} {v w : Fin d → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hδ : 2 * δ < 1) (hθ0 : 0 ≤ θ)
    (hτ0 : 0 ≤ τ)
    (h1 : δ + (θ + δ) * ρ ≤ ρ * (1 - 2 * δ))
    (h2 : (θ + δ) * η + δ * ρ + 3 * δ * τ ≤ η * (1 - 2 * δ))
    (hV : V = diagonal v + G) (hv : v i₀ = 1) (hvθ : ∀ i, i ≠ i₀ → |v i| ≤ θ) (hG : fro G ≤ δ)
    (hcomm : V * Q = Q * V) (hQ : NearDiag i₀ ρ η Q (diagonal w))
    (hτ : TrBd (pRest i₀ * diagonal w * pRest i₀) τ)
    (hτ' : TrBd (pRest i₀ * diagonal (fun i => v i * w i) * pRest i₀) τ) :
    NearDiag i₀ ρ η (V * Q) (diagonal fun i => v i * w i) ∧
      (V * Q) i₀ i₀ ≤ (1 + 2 * δ) * Q i₀ i₀ := by
  set P := pOne i₀ with hP
  set N := pRest i₀ with hN
  set x := Q i₀ i₀ with hx
  have hx0 : 0 < x := hQ.pos
  have hPn : ‖P‖ ≤ 1 := norm_pOne_le i₀
  have hNn : ‖N‖ ≤ 1 := norm_pRest_le i₀
  have hGn : ‖G‖ ≤ δ := (norm_le_fro G).trans hG
  have fs : ∀ K R M : Mat, ‖K‖ ≤ 1 → ‖R‖ ≤ 1 → fro (K * M * R) ≤ fro M := fun K R M hK hR =>
    (fro_mul_le' _ _).trans ((mul_le_of_le_one_right (fro_nonneg _) hR).trans
      ((fro_mul_le _ _).trans (mul_le_of_le_one_left (fro_nonneg _) hK)))
  have hNP : N * diagonal v * P = 0 := by
    rw [hN, hP, pRest, pOne, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; ext i; split_ifs <;> simp
  have hPN : P * diagonal v * N = 0 := by
    rw [hN, hP, pRest, pOne, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; ext i; split_ifs <;> simp
  have hVNP : fro (N * V * P) ≤ δ := by
    rw [hV, Matrix.mul_add, Matrix.add_mul, hNP, zero_add]; exact (fs _ _ _ hNn hPn).trans hG
  have hVPN : fro (P * V * N) ≤ δ := by
    rw [hV, Matrix.mul_add, Matrix.add_mul, hPN, zero_add]; exact (fs _ _ _ hPn hNn).trans hG
  have hdn : ‖N * diagonal v * N‖ ≤ θ := by
    rw [hN, pRest, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine norm_diag_le hθ0 fun i => ?_
    by_cases hi : i = i₀
    · simp [hi, hθ0]
    · simpa [hi] using hvθ i hi
  have hGN : ‖N * G * N‖ ≤ δ := (norm_le_fro _).trans ((fs _ _ _ hNn hNn).trans hG)
  have hVNN : ‖N * V * N‖ ≤ θ + δ := by
    rw [hV, Matrix.mul_add, Matrix.add_mul]
    exact (norm_add_le _ _).trans (add_le_add hdn hGN)
  have hPQP : P * Q * P = x • P := pOne_sandwich i₀ Q
  have hPQPn : ‖P * Q * P‖ ≤ x := by
    rw [hPQP, norm_smul, Real.norm_of_nonneg hx0.le]; exact mul_le_of_le_one_right hx0.le hPn
  -- the leading entry
  have hlead : |(V * Q) i₀ i₀ - x| ≤ 2 * δ * x := by
    have e1 : (V * Q) i₀ i₀ - x = (P * G * (Q * P)).trace := by
      have e2 : (V * Q) i₀ i₀ = (P * (V * Q) * P).trace := by
        rw [hP, pOne_sandwich, trace_smul, trace_pOne, smul_eq_mul, mul_one]
      have e3 : x = (P * (diagonal v * Q) * P).trace := by
        rw [hP, pOne_sandwich, trace_smul, trace_pOne, smul_eq_mul, mul_one, diagonal_mul, hv,
          one_mul]
      rw [e2, e3, ← trace_sub, hV]
      congr 1; noncomm_ring
    have e4 : Q * P = P * Q * P + N * Q * P := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.add_mul, hP, hN, pOne_add, Matrix.one_mul]
    have h3 : fro (Q * P) ≤ 2 * x := by
      rw [e4]
      refine (fro_add_le _ _).trans ?_
      have h5 := hQ.col
      have h6 : fro (P * Q * P) = x := by
        rw [hPQP, fro_smul, hP, fro_pOne, abs_of_pos hx0, mul_one]
      have h7 := mul_le_mul_of_nonneg_right hρ1 hx0.le
      rw [h6]; linarith
    have h4 : fro (P * G) ≤ δ := (fro_mul_le _ _).trans
      ((mul_le_of_le_one_left (fro_nonneg _) hPn).trans hG)
    rw [e1]
    refine (abs_trace_mul_le _ _).trans ((mul_le_mul h4 h3 (fro_nonneg _) hδ0).trans_eq ?_)
    ring
  have hlo : (1 - 2 * δ) * x ≤ (V * Q) i₀ i₀ := by linarith [(abs_le.1 hlead).1]
  have hhi : (V * Q) i₀ i₀ ≤ (1 + 2 * δ) * x := by linarith [(abs_le.1 hlead).2]
  have hx' : 0 < (V * Q) i₀ i₀ := lt_of_lt_of_le (mul_pos (by linarith) hx0) hlo
  refine ⟨⟨hx', ?_, ?_, ?_⟩, hhi⟩
  · rw [split_mul i₀]
    refine (fro_add_le _ _).trans ?_
    have a1 := (fro_mul_le' (N * V * P) (P * Q * P)).trans
      (mul_le_mul hVNP hPQPn (norm_nonneg _) hδ0)
    have a2 := (fro_mul_le (N * V * N) (N * Q * P)).trans
      (mul_le_mul hVNN hQ.col (fro_nonneg _) (by linarith))
    have a3 := mul_le_mul_of_nonneg_right h1 hx0.le
    have a4 := mul_le_mul_of_nonneg_left hlo hρ0
    linarith
  · rw [hcomm, split_mul i₀, ← hcomm]
    refine (fro_add_le _ _).trans ?_
    have a1 := (fro_mul_le (P * Q * P) (P * V * N)).trans
      (mul_le_mul hPQPn hVPN (fro_nonneg _) hx0.le)
    have a2 := (fro_mul_le' (P * Q * N) (N * V * N)).trans
      (mul_le_mul hQ.row hVNN (norm_nonneg _) (mul_nonneg hρ0 hx0.le))
    have a3 := mul_le_mul_of_nonneg_right h1 hx0.le
    have a4 := mul_le_mul_of_nonneg_left hlo hρ0
    linarith
  · have hDD : N * diagonal v * N * (N * diagonal w * N)
        = N * diagonal (fun i => v i * w i) * N := by
      rw [hN, pRest]
      simp only [diagonal_mul_diagonal]
      congr 1; ext i; split_ifs <;> simp
    set R := N * Q * N with hR
    have hRb : TrBd R ((η + τ) * x) := by
      have := hQ.rest.add (hτ.smul x)
      rw [sub_add_cancel, abs_of_pos hx0] at this
      exact this.mono (by linarith)
    have e1 : N * (V * Q) * N - (V * Q) i₀ i₀ • (N * diagonal (fun i => v i * w i) * N)
        = N * V * P * (P * Q * N) + N * G * N * R
          + N * diagonal v * N * (R - x • (N * diagonal w * N))
          + (x - (V * Q) i₀ i₀) • (N * diagonal (fun i => v i * w i) * N) := by
      rw [split_mul i₀ N V Q N, Matrix.mul_sub, Matrix.mul_smul, hDD, sub_smul]
      have : N * V * N * R = N * G * N * R + N * diagonal v * N * R := by
        rw [hV]; noncomm_ring
      rw [this]; abel
    rw [e1]
    have hητ : 0 ≤ (η + τ) * x := by positivity
    have b1 := (trBd_mul (N * V * P) (P * Q * N)).mono
      (mul_le_mul hVNP hQ.row (fro_nonneg _) hδ0)
    have b2 := (hRb.mul_left hητ (N * G * N)).mono (mul_le_mul_of_nonneg_right hGN hητ)
    have hηx : 0 ≤ η * x := by positivity
    have b3 := (hQ.rest.mul_left hηx (N * diagonal v * N)).mono
      (mul_le_mul_of_nonneg_right hdn hηx)
    have hlead' : |x - (V * Q) i₀ i₀| ≤ 2 * δ * x := by rw [abs_sub_comm]; exact hlead
    have b4 := (hτ'.smul (x - (V * Q) i₀ i₀)).mono (mul_le_mul_of_nonneg_right hlead' hτ0)
    refine (((b1.add b2).add b3).add b4).mono ?_
    have a3 := mul_le_mul_of_nonneg_right h2 hx0.le
    have a4 := mul_le_mul_of_nonneg_left hlo hη0
    linarith

/-- Any number of equal blocks after a first one. -/
lemma NearDiag.iterate {i₀ : Fin d} {ρ η δ θ τ : ℝ} {Q V G : Mat} {v w : Fin d → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hδ : 2 * δ < 1) (hθ0 : 0 ≤ θ)
    (hτ0 : 0 ≤ τ)
    (h1 : δ + (θ + δ) * ρ ≤ ρ * (1 - 2 * δ))
    (h2 : (θ + δ) * η + δ * ρ + 3 * δ * τ ≤ η * (1 - 2 * δ))
    (hV : V = diagonal v + G) (hv : v i₀ = 1) (hvθ : ∀ i, i ≠ i₀ → |v i| ≤ θ) (hG : fro G ≤ δ)
    (hcomm : V * Q = Q * V) (hQ : NearDiag i₀ ρ η Q (diagonal w))
    (hτ : ∀ k : ℕ, TrBd (pRest i₀ * diagonal (fun i => v i ^ k * w i) * pRest i₀) τ) (k : ℕ) :
    NearDiag i₀ ρ η (V ^ k * Q) (diagonal fun i => v i ^ k * w i) ∧
      (V ^ k * Q) i₀ i₀ ≤ (1 + 2 * δ) ^ k * Q i₀ i₀ := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    have hc : V * (V ^ k * Q) = V ^ k * Q * V := by
      rw [← Matrix.mul_assoc, ← pow_succ', pow_succ, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    have hw : (fun i => v i * (v i ^ k * w i)) = fun i => v i ^ (k + 1) * w i := by
      ext i; rw [pow_succ']; ring
    have h := NearDiag.step hρ0 hρ1 hη0 hδ0 hδ hθ0 hτ0 h1 h2 hV hv hvθ hG hc ih.1 (hτ k)
      (by rw [hw]; exact hτ (k + 1))
    rw [hw, ← Matrix.mul_assoc, ← pow_succ'] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by linarith)

/-- The margin `tr (cQ) - ‖cQ‖_F²` is positive once the leading entry of `cQ` is at most `1/32`. -/
lemma NearDiag.margin {i₀ : Fin d} {ρ η c σ : ℝ} {Q : Mat} {y : Fin d → ℝ}
    (hρ1 : ρ ≤ 1 / 4) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) (hc : 0 < c)
    (hQ : NearDiag i₀ ρ η Q (diagonal y)) (hlam : c * Q i₀ i₀ ≤ 1 / 32)
    (hσ : (pRest i₀ * diagonal y * pRest i₀).trace = σ) (hσ0 : -(1 / 8) ≤ σ)
    (hσ2 : frobSq (pRest i₀ * diagonal y * pRest i₀) ≤ σ + 1 / 4) :
    frobSq (c • Q) < (c • Q).trace := by
  set P := pOne i₀ with hP
  set N := pRest i₀ with hN
  set x := Q i₀ i₀ with hx
  have hx0 : 0 < x := hQ.pos
  have hηx : 0 ≤ η * x := by positivity
  have hPN : P + N = 1 := pOne_add i₀
  have eQ : Q = P * Q * P + N * Q * P + P * Q * N + N * Q * N := by
    calc Q = (P + N) * Q * (P + N) := by rw [hPN, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by noncomm_ring
  have hNP0 : N * P = 0 := by
    rw [hN, hP, pRest, pOne, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; ext i; split_ifs <;> simp
  have hPN0 : P * N = 0 := by
    rw [hN, hP, pRest, pOne, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; ext i; split_ifs <;> simp
  have hPQP : P * Q * P = x • P := pOne_sandwich i₀ Q
  have ht : Q.trace = x + (N * Q * N).trace := by
    conv_lhs => rw [eQ]
    rw [trace_add, trace_add, trace_add, hPQP, trace_smul, hP, trace_pOne, ← hP,
      trace_mul_comm (N * Q) P, ← Matrix.mul_assoc, hPN0, Matrix.zero_mul,
      trace_mul_comm (P * Q) N, ← Matrix.mul_assoc, hNP0, Matrix.zero_mul, trace_zero]
    simp
  have ht2 : x * (1 + σ - η) ≤ Q.trace := by
    have h1 := (abs_le.1 (hQ.rest.abs_trace_le hηx)).1
    rw [trace_sub, trace_smul, hσ, smul_eq_mul] at h1
    rw [ht]; linarith
  set r := √(σ + 1 / 4) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = σ + 1 / 4 := Real.sq_sqrt (by linarith)
  have hf : fro Q ≤ x * (7 / 4 + r) := by
    have h1 : fro (N * Q * N) ≤ η * x + x * r := by
      have h2 := fro_add_le (N * Q * N - x • (N * diagonal y * N)) (x • (N * diagonal y * N))
      rw [sub_add_cancel, fro_smul, abs_of_pos hx0] at h2
      have h3 : fro (N * diagonal y * N) ≤ r := Real.sqrt_le_sqrt hσ2
      have h4 := mul_le_mul_of_nonneg_left h3 hx0.le
      linarith [hQ.rest.fro_le hηx]
    have h6 : fro (P * Q * P) = x := by
      rw [hPQP, fro_smul, hP, fro_pOne, abs_of_pos hx0, mul_one]
    have h7 : fro Q ≤ fro (P * Q * P) + fro (N * Q * P) + fro (P * Q * N) + fro (N * Q * N) := by
      conv_lhs => rw [eQ]
      linarith [fro_add_le (P * Q * P + N * Q * P + P * Q * N) (N * Q * N),
        fro_add_le (P * Q * P + N * Q * P) (P * Q * N), fro_add_le (P * Q * P) (N * Q * P)]
    have h8 := hQ.col
    have h9 := hQ.row
    have h10 := mul_le_mul_of_nonneg_right hρ1 hx0.le
    have h11 := mul_le_mul_of_nonneg_right hη1 hx0.le
    linarith
  have hf2 : frobSq Q ≤ x ^ 2 * (7 + 2 * σ) := by
    rw [← fro_sq]
    refine (pow_le_pow_left₀ (fro_nonneg _) hf 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (r - 7 / 4)]
  have e1 : frobSq (c • Q) = c ^ 2 * frobSq Q := by
    rw [← fro_sq, fro_smul, mul_pow, sq_abs, fro_sq]
  rw [e1, trace_smul, smul_eq_mul]
  have hl0 : 0 < c * x := mul_pos hc hx0
  calc c ^ 2 * frobSq Q ≤ c ^ 2 * (x ^ 2 * (7 + 2 * σ)) :=
        mul_le_mul_of_nonneg_left hf2 (sq_nonneg _)
    _ = (c * x) * ((c * x) * (7 + 2 * σ)) := by ring
    _ ≤ (c * x) * (1 / 32 * (7 + 2 * σ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam (by linarith)) hl0.le
    _ < (c * x) * (1 + σ - η) := mul_lt_mul_of_pos_left (by linarith) hl0
    _ = c * (x * (1 + σ - η)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht2 hc.le

end

end B301

#print axioms B301.NearDiag.iterate
#print axioms B301.NearDiag.margin
