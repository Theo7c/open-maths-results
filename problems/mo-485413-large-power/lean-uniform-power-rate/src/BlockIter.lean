/-
Step M11 (`uniform-power-rate.md`, section 7.2), deterministic: products of blocks which are close to
a diagonal matrix with a slow part (entries near 1) and a fast part (entries at most 1/2).
NOT the paper's route: the spectral projection is replaced by the coordinate projection `cutP S`
on the slow set `S`, and the four corners of the product are followed one block at a time.
-/
import SpectralRatio
import PowerWeighted

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The projection on the coordinates in `S`. -/
def cutP (S : Finset (Fin d)) : Mat := diagonal fun i => if i ∈ S then 1 else 0

lemma cutP_add (S : Finset (Fin d)) : cutP S + cutP Sᶜ = 1 := by
  rw [cutP, cutP, diagonal_add, ← diagonal_one]
  congr 1; ext i; by_cases h : i ∈ S <;> simp [h]

lemma cutP_mul_self (S : Finset (Fin d)) : cutP S * cutP S = cutP S := by
  rw [cutP, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

lemma norm_cutP_le (S : Finset (Fin d)) : ‖cutP S‖ ≤ 1 :=
  norm_diag_le zero_le_one fun i => by split_ifs <;> simp

lemma norm_corner_le {S T : Finset (Fin d)} (Q : Mat) : ‖cutP S * Q * cutP T‖ ≤ ‖Q‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_cutP_le T)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cutP_le S))

/-- One product, split over the middle index. -/
lemma corner_mul (S T U : Finset (Fin d)) (Q R : Mat) :
    cutP T * (Q * R) * cutP U = (cutP T * Q * cutP S) * (cutP S * R * cutP U)
      + (cutP T * Q * cutP Sᶜ) * (cutP Sᶜ * R * cutP U) := by
  have h1 := cutP_mul_self S
  have h2 := cutP_mul_self Sᶜ
  calc _ = cutP T * Q * (cutP S + cutP Sᶜ) * R * cutP U := by
        rw [cutP_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = cutP T * Q * (cutP S * cutP S) * R * cutP U
          + cutP T * Q * (cutP Sᶜ * cutP Sᶜ) * R * cutP U := by
        rw [h1, h2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The corners of a product of `m + 1` blocks. The off-diagonal corners stay of the size `x` of one
block. -/
theorem corners_iterate {S : Finset (Fin d)} {Q : Mat} {R : ℕ → Mat} {x : ℝ} (hx : 0 ≤ x)
    (hl : ∀ m, R (m + 1) = Q * R m) (hr : ∀ m, R (m + 1) = R m * Q) (hQ : ‖Q‖ ≤ 1)
    (q1 : fro (cutP S * Q * cutP Sᶜ) ≤ x) (q2 : fro (cutP Sᶜ * Q * cutP S) ≤ x)
    (r1 : fro (cutP S * R 0 * cutP Sᶜ) ≤ x) (r2 : fro (cutP Sᶜ * R 0 * cutP S) ≤ x)
    (q3 : ‖cutP Sᶜ * Q * cutP Sᶜ‖ ≤ 1 / 2) (r3 : ‖cutP Sᶜ * R 0 * cutP Sᶜ‖ ≤ 1 / 2)
    {k : ℕ} (hk : 8 * k * x ^ 2 ≤ 1) : ∀ m ≤ k,
      fro (cutP S * R m * cutP Sᶜ) ≤ 3 * x ∧ fro (cutP Sᶜ * R m * cutP S) ≤ 3 * x := by
  have key : ∀ m ≤ k,
      fro (cutP S * R m * cutP Sᶜ) ≤ x * (2 - (1 / 2) ^ m + 8 * m * x ^ 2) ∧
      fro (cutP Sᶜ * R m * cutP S) ≤ x * (2 - (1 / 2) ^ m + 8 * m * x ^ 2) ∧
      ‖cutP Sᶜ * R m * cutP Sᶜ‖ ≤ (1 / 2) ^ (m + 1) + 8 * x ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨r1.trans (by norm_num), r2.trans (by norm_num), r3.trans ?_⟩
      have := sq_nonneg x
      norm_num; linarith
    | succ m ih =>
      intro hm
      obtain ⟨b, c, e⟩ := ih (by omega)
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
      have hm8 : 8 * (m : ℝ) * x ^ 2 ≤ 1 := le_trans (by gcongr) hk
      have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
      have hb3 : fro (cutP S * R m * cutP Sᶜ) ≤ 3 * x := b.trans (by nlinarith)
      have hS : ‖cutP S * Q * cutP S‖ ≤ 1 := (norm_corner_le Q).trans hQ
      have hx2 := sq_nonneg x
      push_cast
      refine ⟨?_, ?_, ?_⟩
      · rw [hl, corner_mul S]
        refine (fro_add_le _ _).trans ?_
        have t1 : fro ((cutP S * Q * cutP S) * (cutP S * R m * cutP Sᶜ))
            ≤ fro (cutP S * R m * cutP Sᶜ) :=
          (fro_mul_le _ _).trans (mul_le_of_le_one_left (fro_nonneg _) hS)
        have t2 : fro ((cutP S * Q * cutP Sᶜ) * (cutP Sᶜ * R m * cutP Sᶜ))
            ≤ x * ((1 / 2) ^ (m + 1) + 8 * x ^ 2) :=
          (fro_mul_le' _ _).trans (mul_le_mul q1 e (norm_nonneg _) hx)
        refine (add_le_add (t1.trans b) t2).trans (le_of_eq ?_)
        rw [pow_succ]; ring
      · rw [hr, corner_mul S]
        refine (fro_add_le _ _).trans ?_
        have t1 : fro ((cutP Sᶜ * R m * cutP S) * (cutP S * Q * cutP S))
            ≤ fro (cutP Sᶜ * R m * cutP S) :=
          (fro_mul_le' _ _).trans (mul_le_of_le_one_right (fro_nonneg _) hS)
        have t2 : fro ((cutP Sᶜ * R m * cutP Sᶜ) * (cutP Sᶜ * Q * cutP S))
            ≤ ((1 / 2) ^ (m + 1) + 8 * x ^ 2) * x :=
          (fro_mul_le _ _).trans (mul_le_mul e q2 (fro_nonneg _) (by positivity))
        refine (add_le_add (t1.trans c) t2).trans (le_of_eq ?_)
        rw [pow_succ]; ring
      · rw [hl, corner_mul S]
        refine (norm_add_le _ _).trans ?_
        have t1 : ‖(cutP Sᶜ * Q * cutP S) * (cutP S * R m * cutP Sᶜ)‖ ≤ x * (3 * x) :=
          (norm_mul_le _ _).trans (mul_le_mul ((norm_le_fro _).trans q2)
            ((norm_le_fro _).trans hb3) (norm_nonneg _) hx)
        have t2 : ‖(cutP Sᶜ * Q * cutP Sᶜ) * (cutP Sᶜ * R m * cutP Sᶜ)‖
            ≤ 1 / 2 * ((1 / 2) ^ (m + 1) + 8 * x ^ 2) :=
          (norm_mul_le _ _).trans (mul_le_mul q3 e (norm_nonneg _) (by norm_num))
        refine (add_le_add t1 t2).trans ?_
        rw [pow_succ _ (m + 1)]; nlinarith
  intro m hm
  obtain ⟨b, c, -⟩ := key m hm
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hm8 : 8 * (m : ℝ) * x ^ 2 ≤ 1 := le_trans (by gcongr) hk
  have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
  exact ⟨b.trans (by nlinarith), c.trans (by nlinarith)⟩

/-- The fast corner of a product of `m + 1` blocks: the diagonal product, an error `8x²` from
excursions into the slow part, and an error which is small RELATIVE to the size `b₀ qᵐ` of the
diagonal product. Trace norms. -/
theorem fast_iterate {S : Finset (Fin d)} {Q : Mat} {R : ℕ → Mat} {x : ℝ} (hx : 0 ≤ x)
    (hl : ∀ m, R (m + 1) = Q * R m)
    (q2 : fro (cutP Sᶜ * Q * cutP S) ≤ x) (q3 : ‖cutP Sᶜ * Q * cutP Sᶜ‖ ≤ 1 / 2)
    {y z : Fin d → ℝ} {η κ q b₀ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hb : 0 ≤ b₀)
    (hηq : η ≤ κ * q) (hηb : η ≤ κ * b₀) (hy : ∀ i, |y i| ≤ q) (hz : ∀ i, |z i| ≤ b₀)
    (dQ : TrBd (cutP Sᶜ * Q * cutP Sᶜ - diagonal y) η)
    (dR : TrBd (cutP Sᶜ * R 0 * cutP Sᶜ - diagonal z) η)
    {k : ℕ} (hr : ∀ m ≤ k, fro (cutP S * R m * cutP Sᶜ) ≤ 3 * x) :
    ∀ m ≤ k, ∃ E G : Mat,
      cutP Sᶜ * R m * cutP Sᶜ = diagonal (fun i => y i ^ m * z i) + E + G ∧
      TrBd E (8 * x ^ 2) ∧ TrBd G (((1 + κ) ^ (m + 1) - 1) * (b₀ * q ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨0, cutP Sᶜ * R 0 * cutP Sᶜ - diagonal z, by simp, fun Y => ?_, dR.mono ?_⟩
    · simp; positivity
    · simpa using hηb
  | succ m ih =>
    intro hm
    obtain ⟨E, G, e, hE, hG⟩ := ih (by omega)
    set F := cutP Sᶜ * Q * cutP Sᶜ with hF
    set D : Mat := diagonal fun i => y i ^ m * z i with hD
    have hDn : ‖D‖ ≤ b₀ * q ^ m := norm_diag_le (by positivity) fun i => by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul (hz i) (pow_le_pow_left₀ (abs_nonneg _) (hy i) m) (by positivity) hb
    have hφ : 0 ≤ (1 + κ) ^ (m + 1) - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    have hbm : 0 ≤ b₀ * q ^ m := by positivity
    have hFn : ‖F‖ ≤ (1 + κ) * q := by
      have h1 : ‖F - diagonal y‖ ≤ η := (norm_le_fro _).trans (dQ.fro_le hη)
      have h2 : ‖(diagonal y : Mat)‖ ≤ q := norm_diag_le hq hy
      have h3 : F = (F - diagonal y) + diagonal y := by abel
      rw [h3]
      exact (norm_add_le _ _).trans (by linarith)
    have hprod : diagonal (fun i => y i ^ (m + 1) * z i) = diagonal y * D := by
      rw [hD, diagonal_mul_diagonal]; congr 1; ext i; ring
    refine ⟨(cutP Sᶜ * Q * cutP S) * (cutP S * R m * cutP Sᶜ) + F * E,
      (F - diagonal y) * D + F * G, ?_, ?_, ?_⟩
    · rw [hl, corner_mul S, e, hprod, ← hF, Matrix.mul_add, Matrix.mul_add, Matrix.sub_mul]
      abel
    · refine ((trBd_mul _ _).add (hE.mul_left (by positivity) F)).mono ?_
      have t1 := mul_le_mul q2 (hr m (by omega)) (fro_nonneg _) hx
      have t2 : ‖F‖ * (8 * x ^ 2) ≤ 1 / 2 * (8 * x ^ 2) := by gcongr
      nlinarith [sq_nonneg x]
    · refine ((dQ.mul_right hη D).add (hG.mul_left (by positivity) F)).mono ?_
      have t1 : ‖D‖ * η ≤ b₀ * q ^ m * (κ * q) := by gcongr
      have t2 : ‖F‖ * (((1 + κ) ^ (m + 1) - 1) * (b₀ * q ^ m))
          ≤ (1 + κ) * q * (((1 + κ) ^ (m + 1) - 1) * (b₀ * q ^ m)) := by gcongr
      refine (add_le_add t1 t2).trans (le_of_eq ?_)
      ring

end B301

#print axioms B301.corners_iterate
#print axioms B301.fast_iterate
