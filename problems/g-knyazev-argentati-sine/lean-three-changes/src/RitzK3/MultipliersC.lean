/-
LINK 3, part C. Step 12: a decoupled principal plane forces `F ≤ R`.
-/
import RitzK3.MultipliersB

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Sorted pairing -/

theorem ml_swap (a b x y : ℝ) (h1 : b ≤ a) (h2 : y ≤ x) :
    |a - x| + |b - y| ≤ |a - y| + |b - x| := by
  rcases abs_cases (a - x) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (b - y) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;>
    linarith [le_abs_self (a - y), neg_abs_le (a - y), le_abs_self (b - x), neg_abs_le (b - x)]

theorem ml_perm (h k : Fin 3 → ℝ) (hh : Antitone h) (hk : Antitone k) (π : Fin 3 ≃ Fin 3) :
    ∑ l, |h l - k l| ≤ ∑ l, |h l - k (π l)| := by
  have h01 : h 1 ≤ h 0 := hh (by decide)
  have h12 : h 2 ≤ h 1 := hh (by decide)
  have k01 : k 1 ≤ k 0 := hk (by decide)
  have k12 : k 2 ≤ k 1 := hk (by decide)
  have n01 : π 0 ≠ π 1 := fun e => absurd (π.injective e) (by decide)
  have n02 : π 0 ≠ π 2 := fun e => absurd (π.injective e) (by decide)
  have n12 : π 1 ≠ π 2 := fun e => absurd (π.injective e) (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have a1 := ml_swap _ _ _ _ h01 k01
  have a2 := ml_swap _ _ _ _ h01 k12
  have a3 := ml_swap _ _ _ _ h12 k01
  have a4 := ml_swap _ _ _ _ h12 k12
  have a5 := ml_swap _ _ _ _ h01 (k12.trans k01)
  have a6 := ml_swap _ _ _ _ h12 (k12.trans k01)
  generalize π 0 = x at n01 n02 ⊢
  generalize π 1 = y at n01 n12 ⊢
  generalize π 2 = z at n02 n12 ⊢
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
    | exact absurd rfl n01
    | exact absurd rfl n02
    | exact absurd rfl n12
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

theorem ml_sum3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ) :
    ∑ l, f l = f i + f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k
    decide
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, add_assoc]

theorem ml_cases3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  revert i j k l
  decide

/-! ## 2. Eigen-data of a 3 x 3 matrix with a decoupled index -/

def MlTwo (H : LkM 3 3) (hH : H.IsHermitian) (i j k : Fin 3) (η : Fin 3 → ℝ) (v w : Fin 3 → ℂ) :
    Prop :=
  (∃ σ : Fin 3 ≃ Fin 3, ∀ l : Fin 3, (eigs H hH).getD (l : ℕ) 0 = η (σ l)) ∧ η i = (H i i).re ∧
    v i = 0 ∧ w i = 0 ∧ lkN v = 1 ∧ lkN w = 1 ∧ lkR v (H *ᵥ v) = η j ∧ lkR w (H *ᵥ w) = η k ∧
    (∀ x : Fin 3 → ℂ, x i = 0 → lkN x = 1 → η k ≤ lkR x (H *ᵥ x) ∧ lkR x (H *ᵥ x) ≤ η j) ∧
    (H j j).re + (H k k).re = η j + η k

theorem ml_two (H : LkM 3 3) (hH : H.IsHermitian) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hd : ∀ l, l ≠ i → H i l = 0) : ∃ η v w, MlTwo H hH i j k η v w := by
  have hd' : ∀ l, l ≠ i → H l i = 0 := by
    intro l hl
    have h := congrFun (congrFun hH l) i
    rw [conjTranspose_apply, hd l hl, star_zero] at h
    exact h.symm
  obtain ⟨e, ei, ej, ek⟩ : ∃ e : Fin 3 ≃ Fin 1 ⊕ Fin 2, e i = Sum.inl 0 ∧ e j = Sum.inr 0 ∧
      e k = Sum.inr 1 := by
    clear hd hd'
    revert i j k
    decide
  have hM : (H.submatrix ![j, k] ![j, k]).IsHermitian := hH.submatrix _
  obtain ⟨U, μ, hμ, -, hU1, hU2, hdM⟩ := sp_diag _ hM
  obtain ⟨W, hW⟩ : ∃ W : LkM 3 3, W = (fromBlocks (1 : LkM 1 1) 0 0 U).submatrix e e := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Fin 3 → ℝ, η = fun l => Sum.elim (fun _ => (H i i).re) μ (e l) := ⟨_, rfl⟩
  have hreal : (((H i i).re : ℝ) : ℂ) = H i i := by
    have h := congrFun (congrFun hH i) i
    rw [conjTranspose_apply] at h
    exact Complex.conj_eq_iff_re.1 h
  have hWs : Wᴴ = (fromBlocks (1 : LkM 1 1) 0 0 Uᴴ).submatrix e e := by
    rw [hW, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_one,
      conjTranspose_zero, conjTranspose_zero]
  have hW1 : Wᴴ * W = 1 := by
    rw [hWs, hW, submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, hU1,
      fromBlocks_one, submatrix_one_equiv]
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.1 hW1
  have hD : lkD η = (fromBlocks (lkD fun _ : Fin 1 => (H i i).re) 0 0 (lkD μ)).submatrix e e := by
    rw [fromBlocks_diagonal, submatrix_diagonal_equiv]
    refine congrArg diagonal (funext fun l => ?_)
    have g : ∀ x : Fin 1 ⊕ Fin 2, ((Sum.elim (fun _ => (H i i).re) μ x : ℝ) : ℂ) =
        Sum.elim (fun _ : Fin 1 => (((H i i).re : ℝ) : ℂ)) (fun i => (μ i : ℂ)) x := by
      rintro (x | x) <;> rfl
    rw [hη]
    exact g (e l)
  have hHW : H = W * lkD η * Wᴴ := by
    rw [hWs, hW, hD, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    rw [← hdM]
    ext a b
    rw [submatrix_apply]
    rcases ml_cases3 hij hik hjk a with rfl | rfl | rfl <;>
      rcases ml_cases3 hij hik hjk b with rfl | rfl | rfl
    · rw [ei, fromBlocks_apply₁₁, lkD_app, hreal]
    · rw [ei, ej, fromBlocks_apply₁₂, hd _ hij.symm]; rfl
    · rw [ei, ek, fromBlocks_apply₁₂, hd _ hik.symm]; rfl
    · rw [ei, ej, fromBlocks_apply₂₁, hd' _ hij.symm]; rfl
    · rw [ej, fromBlocks_apply₂₂]; rfl
    · rw [ej, ek, fromBlocks_apply₂₂]; rfl
    · rw [ei, ek, fromBlocks_apply₂₁, hd' _ hik.symm]; rfl
    · rw [ej, ek, fromBlocks_apply₂₂]; rfl
    · rw [ek, fromBlocks_apply₂₂]; rfl
  have hηi : η i = (H i i).re := by rw [hη]; simp only [ei, Sum.elim_inl]
  have hηj : η j = μ 0 := by rw [hη]; simp only [ej, Sum.elim_inr]
  have hηk : η k = μ 1 := by rw [hη]; simp only [ek, Sum.elim_inr]
  have hjkη : η k ≤ η j := by rw [hηj, hηk]; exact hμ (by decide)
  have hWi : ∀ l, l ≠ i → W i l = 0 ∧ W l i = 0 := by
    intro l hl
    rw [hW, submatrix_apply, submatrix_apply, ei]
    rcases ml_cases3 hij hik hjk l with rfl | rfl | rfl
    · exact absurd rfl hl
    · rw [ej]; exact ⟨rfl, rfl⟩
    · rw [ek]; exact ⟨rfl, rfl⟩
  have hform : ∀ x : Fin 3 → ℂ, lkR x (H *ᵥ x) =
      ∑ l, η l * (((Wᴴ *ᵥ x) l).re ^ 2 + ((Wᴴ *ᵥ x) l).im ^ 2) := by
    intro x
    have h1 : H *ᵥ x = W *ᵥ (lkD η *ᵥ (Wᴴ *ᵥ x)) := by
      rw [mulVec_mulVec, mulVec_mulVec, ← hHW]
    rw [h1, lkR_mulVec, lkR_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hcol : ∀ m, lkN (fun s => W s m) = 1 ∧ lkR (fun s => W s m) (H *ᵥ fun s => W s m) = η m := by
    intro m
    have h1 : lkN (fun s => W s m) = 1 := by
      rw [lk_col, hW1, Matrix.one_apply_eq, Complex.one_re]
    refine ⟨h1, ?_⟩
    have h2 : Wᴴ *ᵥ (fun s => W s m) = fun l => if l = m then 1 else 0 := by
      funext l
      have h3 := congrFun (congrFun hW1 l) m
      rw [Matrix.one_apply] at h3
      exact h3
    rw [hform, h2, Finset.sum_eq_single m]
    · simp
    · intro l _ hl; simp [hl]
    · exact fun h => absurd (Finset.mem_univ m) h
  refine ⟨η, fun s => W s j, fun s => W s k, ?_, hηi, (hWi j hij.symm).1, (hWi k hik.symm).1,
    (hcol j).1, (hcol k).1, (hcol j).2, (hcol k).2, ?_, ?_⟩
  · refine ⟨Tuple.sort fun l => -η l, fun l => ?_⟩
    have hm := Tuple.monotone_sort fun l => -η l
    obtain ⟨-, g2, g3⟩ := sp_diag_reindex H W η (Tuple.sort fun l => -η l) hW1 hW2 hHW
    exact lk_eigs_of_diag H _ hH (fun l => η (Tuple.sort (fun l => -η l) l))
      (fun a b hab => neg_le_neg_iff.1 (hm hab)) g2 g3 l
  · intro x hx hx1
    have hy : (Wᴴ *ᵥ x) i = 0 := by
      show ∑ l, Wᴴ i l * x l = 0
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, hx, mul_zero]
      · rw [conjTranspose_apply, (hWi l hl).2, star_zero, zero_mul]
    have hn : lkN (Wᴴ *ᵥ x) = 1 := by
      rw [lk_iso Wᴴ (by rw [conjTranspose_conjTranspose]; exact hW2), hx1]
    rw [lkN_sum, ml_sum3 hij hik hjk, hy] at hn
    rw [hform, ml_sum3 hij hik hjk, hy]
    simp only [Complex.zero_re, Complex.zero_im] at hn ⊢
    have p1 : 0 ≤ ((Wᴴ *ᵥ x) j).re ^ 2 + ((Wᴴ *ᵥ x) j).im ^ 2 := by positivity
    have p2 : 0 ≤ ((Wᴴ *ᵥ x) k).re ^ 2 + ((Wᴴ *ᵥ x) k).im ^ 2 := by positivity
    generalize ((Wᴴ *ᵥ x) j).re ^ 2 + ((Wᴴ *ᵥ x) j).im ^ 2 = α at hn p1 ⊢
    generalize ((Wᴴ *ᵥ x) k).re ^ 2 + ((Wᴴ *ᵥ x) k).im ^ 2 = β at hn p2 ⊢
    obtain rfl : β = 1 - α := by linarith
    constructor <;> nlinarith [mul_nonneg p1 (sub_nonneg.2 hjkη), mul_nonneg p2 (sub_nonneg.2 hjkη)]
  · have h1 : H.trace = (lkD η).trace := by
      rw [hHW, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
    have h2 : ∑ l, (H l l).re = ∑ l, η l := by
      have h3 := congrArg Complex.re h1
      rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum] at h3
      simpa only [Matrix.diag_apply, lkD_app, Complex.ofReal_re] using h3
    rw [ml_sum3 hij hik hjk, ml_sum3 hij hik hjk, hηi] at h2
    linarith

/-! ## 3. Levels for a decoupled plane -/

theorem ml_dec_level (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j < k) (τ : ℝ) (hτ : 0 < τ)
    (hτc : 2 * c k * τ = c j * (1 + τ ^ 2)) (t : Fin 3 → ℝ) (ti : t i = 1) (tj : t j = 1)
    (tk : t k = τ) (F F' : LkM 3 3) (ρ : Fin 3 → ℝ)
    (hρ : ∀ l, ρ l ≠ 0) (hTF : lkD t * F = F' * lkD ρ)
    (hsupp : ∀ l m, F l m ≠ 0 → (l = i ↔ m = i)) (e : ℕ) (he : e < 3) :
    MlLevel c F F' (lkTau c e) e := by
  obtain ⟨E, hE⟩ : ∃ E : Fin 3, E = ⟨e, he⟩ := ⟨_, rfl⟩
  have hsig : ∀ x, c E ≤ x → Real.sqrt (1 - x ^ 2) ≤ lkTau c e := by
    intro x hx
    rw [lkTau_of_lt c e he, ← hE]
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (hc0 _) hx 2) 1)
  have ht : ∀ l, 0 < t l := by
    intro l
    rcases ml_cases3 hij hik hjk.ne l with rfl | rfl | rfl
    · rw [ti]; exact one_pos
    · rw [tj]; exact one_pos
    · rw [tk]; exact hτ
  obtain ⟨s, b, hs, hb0, hb1, hbE, hbj, hbk⟩ : ∃ s b : ℝ, 0 < s ∧ 0 ≤ b ∧ b ≤ 1 ∧ c E ≤ b ∧
      (E ≤ j → 2 * c j * (s * 1) = b * (1 + (s * 1) ^ 2)) ∧
      (E ≤ k → 2 * c k * (s * τ) = b * (1 + (s * τ) ^ 2)) := by
    by_cases h1 : E ≤ j
    · refine ⟨1, c j, one_pos, hc0 j, hc1 j, hc h1, fun _ => by ring, fun _ => ?_⟩
      rw [one_mul]; exact hτc
    · by_cases h2 : E ≤ k
      · refine ⟨τ⁻¹, c k, inv_pos.2 hτ, hc0 k, hc1 k, hc h2, fun h => absurd h h1, fun _ => ?_⟩
        rw [inv_mul_cancel₀ hτ.ne']; ring
      · exact ⟨1, c E, one_pos, hc0 _, hc1 _, le_rfl, fun h => absurd h h1, fun h => absurd h h2⟩
  obtain ⟨a, ha0, ha1, haE, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ c E ≤ a ∧
      (E ≤ i → 2 * c i * 1 = a * (1 + (1 : ℝ) ^ 2)) := by
    by_cases h1 : E ≤ i
    · exact ⟨c i, hc0 i, hc1 i, hc h1, fun _ => by ring⟩
    · exact ⟨c E, hc0 _, hc1 _, le_rfl, fun h => absurd h h1⟩
  refine ⟨fun l => if l = i then 1 else s * t l, fun m => if m = i then ρ i else s * ρ m,
    fun l => if l = i then a else b, Finset.univ.filter fun l => l < E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    show 0 < if l = i then 1 else s * t l
    split
    · exact one_pos
    · exact mul_pos hs (ht l)
  · intro m
    show (if m = i then ρ i else s * ρ m) ≠ 0
    split
    · exact hρ i
    · exact mul_ne_zero hs.ne' (hρ m)
  · ext l m
    have g := congrFun (congrFun hTF l) m
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g ⊢
    by_cases hF : F l m = 0
    · rw [hF, mul_zero] at g
      have g2 := (mul_eq_zero.1 g.symm).resolve_right (Complex.ofReal_ne_zero.2 (hρ m))
      rw [hF, g2, mul_zero, zero_mul]
    · have h1 := hsupp l m hF
      by_cases hl : l = i
      · have hm := h1.1 hl
        subst hl
        subst hm
        rw [ti] at g
        simpa using g
      · have hm : m ≠ i := fun h => hl (h1.2 h)
        simp only [if_neg hl, if_neg hm]
        push_cast
        linear_combination (s : ℂ) * g
  · intro l
    show 0 ≤ (if l = i then a else b) ∧ (if l = i then a else b) ≤ 1 ∧
      Real.sqrt (1 - (if l = i then a else b) ^ 2) ≤ _
    split
    · exact ⟨ha0, ha1, hsig a haE⟩
    · exact ⟨hb0, hb1, hsig b hbE⟩
  · intro l l' m h1 h2
    have h3 : l = i ↔ l' = i := (hsupp l m h1).trans (hsupp l' m h2).symm
    show (if l = i then a else b) = if l' = i then a else b
    simp only [h3]
  · have h : ∀ E : Fin 3, (Finset.univ.filter fun l => l < E).card ≤ (E : ℕ) := by decide
    have h2 := h E
    rw [hE] at h2 ⊢
    exact h2
  · intro l hl
    have hl2 : E ≤ l := by
      by_contra h
      exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, not_le.1 h⟩)
    show 2 * c l * (if l = i then 1 else s * t l) =
      (if l = i then a else b) * (1 + (if l = i then 1 else s * t l) ^ 2)
    rcases ml_cases3 hij hik hjk.ne l with rfl | rfl | rfl
    · rw [if_pos rfl, if_pos rfl]; exact ha hl2
    · rw [if_neg hij.symm, if_neg hij.symm, tj]; exact hbj hl2
    · rw [if_neg hik.symm, if_neg hik.symm, tk]; exact hbk hl2

/-! ## 4. The frames -/

/-- Columns `e_i`, `x`, `y` at positions `i`, `j`, and the third one. -/
def mlFr (i j : Fin 3) (x y : Fin 3 → ℂ) : LkM 3 3 :=
  Matrix.of fun a m => if m = i then (if a = i then 1 else 0) else if m = j then x a else y a

theorem ml_diag_form (H F : LkM 3 3) (m : Fin 3) :
    ((Fᴴ * H * F) m m).re = lkR (fun a => F a m) (H *ᵥ fun a => F a m) := by
  rw [Matrix.mul_assoc]
  rfl

theorem ml_single_form (H : LkM 3 3) (i : Fin 3) :
    lkR (fun a => if a = i then (1 : ℂ) else 0) (H *ᵥ fun a => if a = i then (1 : ℂ) else 0) =
      (H i i).re := by
  rw [lkR_sum, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro b _ hb; simp [hb]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem ml_fr_orth {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3 → Bool)
    (hp : p j ≠ p k) (x y : Fin 3 → ℂ) (hx : x i = 0) (hy : y i = 0) (hx1 : lkN x = 1)
    (hy1 : lkN y = 1) : MlOrth p (mlFr i j x y) := by
  have hself : ∀ z : Fin 3 → ℂ, lkN z = 1 → ∑ a, star (z a) * z a = 1 := by
    intro z hz
    have h4 : ∑ a, star (z a) * z a = ((∑ l, ‖z l‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun l _ => sp_star_mul (z l)
    have h5 : (∑ l, ‖z l‖ ^ 2 : ℝ) = 1 := by
      rw [← sp_norm_dot]
      exact hz
    rw [h4, h5, Complex.ofReal_one]
  have hent : ∀ l m, ((mlFr i j x y)ᴴ * mlFr i j x y) l m =
      ∑ a, star (mlFr i j x y a l) * mlFr i j x y a m := fun l m => rfl
  intro l m hlm
  rw [hent]
  rcases ml_cases3 hij hik hjk l with rfl | rfl | rfl <;>
    rcases ml_cases3 hij hik hjk m with rfl | rfl | rfl
  · simp [mlFr]
  · simp [mlFr, hij, hij.symm, hx]
  · simp [mlFr, hik, hik.symm, hjk.symm, hy]
  · simp [mlFr, hij, hij.symm, hx]
  · simpa [mlFr, hij.symm] using hself x hx1
  · exact absurd hlm hp
  · simp [mlFr, hik, hik.symm, hjk.symm, hy]
  · exact absurd hlm.symm hp
  · simpa [mlFr, hik.symm, hjk.symm] using hself y hy1

/-- The two estimates in a decoupled plane, `c 0 > 0`. -/
theorem ml_dec_core {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j < k) (η ζ : Fin 3 → ℝ)
    (v w v' w' : Fin 3 → ℂ) (hH : MlTwo _ hXA i j k η v w) (hK : MlTwo _ hYA i j k ζ v' w') :
    |η i - ζ i| + (η j - ζ j) - (η k - ζ k) ≤
        ∑ l ∈ Finset.range 3, spread A hA (l + 1) * lkTau c l ∧
      |η i - ζ i| + |(η j - ζ j) + (η k - ζ k)| ≤
        ∑ l ∈ Finset.range 3, spread A hA (l + 1) * lkTau c l := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨-, ei, vi, wi, v1, w1, vH, wH, -, tr⟩ := hH
  obtain ⟨-, ei', -, -, -, -, -, -, ray', tr'⟩ := hK
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : ℝ, 0 < τ ∧ 2 * c k * τ = c j * (1 + τ ^ 2) := by
    have hcj : 0 < c j := h0.trans_le (hc (Fin.zero_le j))
    obtain ⟨t, -, ht1, hct⟩ := lk_mult ![c j, c k, c k] (by
      intro a b hab
      have := hc hjk.le
      fin_cases a <;> fin_cases b <;> simp_all) hcj
    exact ⟨t 1, zero_lt_one.trans_le (ht1 1), hct 1⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 → ℝ, t = fun l => if l = k then τ else 1 := ⟨_, rfl⟩
  have ti : t i = 1 := by rw [ht]; exact if_neg hik
  have tj : t j = 1 := by rw [ht]; exact if_neg hjk.ne
  have tk : t k = τ := by rw [ht]; exact if_pos rfl
  have tpos : ∀ l, 0 < t l := by
    intro l
    rw [ht]
    show 0 < if l = k then τ else 1
    split
    · exact hτ
    · exact one_pos
  have hsgn : ∀ x : ℝ, (if decide (0 ≤ x) then (1 : ℝ) else -1) * x = |x| := by
    intro x
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]; simp [h]
    · rw [abs_of_neg (not_le.1 h)]; simp [h]
  have hanti := lkTau_antitone c hc hc0 hc1
  constructor
  · -- opposite signs
    obtain ⟨m1, x', hm1, hx', ex'⟩ := lk_unit _ (lk_diag_ne tpos v v1)
    obtain ⟨m2, y', hm2, hy', ey'⟩ := lk_unit _ (lk_diag_ne tpos w w1)
    have ex : ∀ a, (t a : ℂ) * v a = (m1 : ℂ) * x' a := fun a => by
      have h := congrFun ex' a
      rw [mulVec_diagonal] at h
      exact h
    have ey : ∀ a, (t a : ℂ) * w a = (m2 : ℂ) * y' a := fun a => by
      have h := congrFun ey' a
      rw [mulVec_diagonal] at h
      exact h
    have xi' : x' i = 0 := by
      have h := ex i
      rw [vi, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Complex.ofReal_ne_zero.2 hm1.ne')
    have yi' : y' i = 0 := by
      have h := ey i
      rw [wi, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Complex.ofReal_ne_zero.2 hm2.ne')
    obtain ⟨p, hp⟩ : ∃ p : Fin 3 → Bool, p = fun l =>
      if l = i then decide (0 ≤ η i - ζ i) else if l = j then true else false := ⟨_, rfl⟩
    have pi : p i = decide (0 ≤ η i - ζ i) := by rw [hp]; exact if_pos rfl
    have pj : p j = true := by rw [hp]; simp [hij.symm]
    have pk : p k = false := by rw [hp]; simp [hik.symm, hjk.ne']
    have hpjk : p j ≠ p k := by rw [pj, pk]; decide
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 3 → ℝ, ρ = fun l => if l = i then 1 else if l = j then m1 else m2 :=
      ⟨_, rfl⟩
    have hρ0 : ∀ l, ρ l ≠ 0 := by
      intro l
      rw [hρ]
      show (if l = i then (1 : ℝ) else if l = j then m1 else m2) ≠ 0
      split
      · exact one_ne_zero
      · split
        · exact hm1.ne'
        · exact hm2.ne'
    have hTF : lkD t * mlFr i j v w = mlFr i j x' y' * lkD ρ := by
      ext a m
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hρ]
      by_cases hm : m = i
      · subst hm
        by_cases ha : a = m
        · subst ha; simp [mlFr, ti]
        · simp [mlFr, ha]
      · by_cases hm' : m = j
        · subst hm'
          simp only [mlFr, Matrix.of_apply, if_neg hm, if_true]
          rw [ex a]; ring
        · simp only [mlFr, Matrix.of_apply, if_neg hm, if_neg hm']
          rw [ey a]; ring
    have hsupp : ∀ l m, mlFr i j v w l m ≠ 0 → (l = i ↔ m = i) := by
      intro l m h
      by_cases hm : m = i
      · subst hm
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        by_contra hl
        exact h (by simp [mlFr, hl])
      · refine ⟨fun hl => ?_, fun h => absurd h hm⟩
        subst hl
        refine absurd ?_ h
        simp only [mlFr, Matrix.of_apply, if_neg hm]
        split
        · exact vi
        · exact wi
    have hkey := ml_key hd A hA X Y hX hY c hc0 hXY p (mlFr i j v w) (mlFr i j x' y')
      (ml_fr_orth hij hik hjk.ne p hpjk v w vi wi v1 w1)
      (ml_fr_orth hij hik hjk.ne p hpjk x' y' xi' yi' hx' hy') (lkTau c) hanti (lkTau_nonneg c)
      (ml_dec_level c hc hc0 hc1 hij hik hjk τ hτ hτc t ti tj tk _ _ ρ hρ0 hTF hsupp)
    rw [ml_sum3 hij hik hjk.ne] at hkey
    simp only [ml_diag_form] at hkey
    have ci : ∀ x y : Fin 3 → ℂ, (fun a => mlFr i j x y a i) = fun a => if a = i then 1 else 0 :=
      fun x y => by funext a; simp [mlFr]
    have cj : ∀ x y : Fin 3 → ℂ, (fun a => mlFr i j x y a j) = x :=
      fun x y => by funext a; simp [mlFr, hij.symm]
    have ck : ∀ x y : Fin 3 → ℂ, (fun a => mlFr i j x y a k) = y :=
      fun x y => by funext a; simp [mlFr, hik.symm, hjk.ne']
    rw [ci, ci, cj, cj, ck, ck, ml_single_form, ml_single_form, ← ei, ← ei', pi, pj, pk, hsgn, vH,
      wH, if_pos rfl, if_neg Bool.false_ne_true] at hkey
    have r1 := (ray' x' xi' hx').2
    have r2 := (ray' y' yi' hy').1
    linarith
  · -- equal signs
    obtain ⟨p, hp⟩ : ∃ p : Fin 3 → Bool, p = fun l =>
      if l = i then decide (0 ≤ η i - ζ i) else decide (0 ≤ (η j - ζ j) + (η k - ζ k)) := ⟨_, rfl⟩
    have pi : p i = decide (0 ≤ η i - ζ i) := by rw [hp]; exact if_pos rfl
    have pj : p j = decide (0 ≤ (η j - ζ j) + (η k - ζ k)) := by rw [hp]; exact if_neg hij.symm
    have pk : p k = decide (0 ≤ (η j - ζ j) + (η k - ζ k)) := by rw [hp]; exact if_neg hik.symm
    have ho : MlOrth p 1 := by
      intro l m _
      rw [Matrix.mul_one, conjTranspose_one, Matrix.one_apply]
    have hkey := ml_key hd A hA X Y hX hY c hc0 hXY p 1 1 ho ho (lkTau c) hanti (lkTau_nonneg c)
      (ml_dec_level c hc hc0 hc1 hij hik hjk τ hτ hτc t ti tj tk 1 1 t (fun l => (tpos l).ne')
        (by rw [Matrix.mul_one, Matrix.one_mul]) (fun l m h => by
          have h2 : l = m := by
            by_contra h3
            exact h (Matrix.one_apply_ne h3)
          rw [h2]))
    rw [ml_sum3 hij hik hjk.ne, conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, pi, pj, pk, ← ei, ← ei', hsgn] at hkey
    have h3 := hsgn ((η j - ζ j) + (η k - ζ k))
    generalize (if decide (0 ≤ (η j - ζ j) + (η k - ζ k)) then (1 : ℝ) else -1) = q at h3 hkey
    rw [← h3]
    have h4 : q * (η j - ζ j + (η k - ζ k)) = q * (((Xᴴ * A * X) j j).re - ((Yᴴ * A * Y) j j).re) +
        q * (((Xᴴ * A * X) k k).re - ((Yᴴ * A * Y) k k).re) := by
      linear_combination q * tr' - q * tr
    linarith

theorem ml_total_swap {d : ℕ} (A : LkM d d) (X Y : LkM d 3)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA = total A Y X hYA hXA :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- **Step 12** for `c 0 > 0`. -/
theorem ml_dec_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (i : Fin 3) (hH : ∀ l, l ≠ i → (Xᴴ * A * X) i l = 0) (hK : ∀ l, l ≠ i → (Yᴴ * A * Y) i l = 0) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j < k := by
    clear hH hK
    revert i
    decide
  obtain ⟨η, v, w, h1⟩ := ml_two _ hXA hij hik hjk.ne hH
  obtain ⟨ζ, v', w', h2⟩ := ml_two _ hYA hij hik hjk.ne hK
  obtain ⟨b1, b2⟩ := ml_dec_core hd A hA X Y hX hY c hc h0 hXY hXA hYA hij hik hjk η ζ v w v' w' h1 h2
  obtain ⟨b3, -⟩ := ml_dec_core hd A hA Y X hY hX c hc h0 (lk_cos_symm X Y c hXY) hYA hXA hij hik
    hjk ζ η v' w' v w h2 h1
  obtain ⟨σ, hσ⟩ := h1.1
  obtain ⟨π, hπ⟩ := h2.1
  have hanti : ∀ (Z : LkM d 3) (hZ : (Zᴴ * A * Z).IsHermitian),
      Antitone fun l : Fin 3 => (eigs _ hZ).getD (l : ℕ) 0 := fun Z hZ a b hab =>
    sp_getD_antitone _ hZ a b hab b.2
  have h3 := ml_perm _ _ (hanti X hXA) (hanti Y hYA) (σ.trans π.symm)
  have h4 : ∑ l : Fin 3, |(eigs _ hXA).getD (l : ℕ) 0 -
      (eigs _ hYA).getD (((σ.trans π.symm) l : Fin 3) : ℕ) 0| = ∑ m, |η m - ζ m| := by
    rw [← Equiv.sum_comp σ fun m => |η m - ζ m|]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hσ, hπ, Equiv.trans_apply, Equiv.apply_symm_apply]
  have h5 : total A X Y hXA hYA ≤ ∑ m, |η m - ζ m| := by
    rw [← h4]
    exact h3
  refine h5.trans ?_
  rw [ml_sum3 hij hik hjk.ne]
  rw [abs_sub_comm (ζ i)] at b3
  rcases abs_cases (η j - ζ j) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (η k - ζ k) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2]
  · linarith [le_abs_self ((η j - ζ j) + (η k - ζ k))]
  · linarith
  · linarith
  · linarith [neg_abs_le ((η j - ζ j) + (η k - ζ k))]

/-- **Step 12.** -/
theorem ml_dec {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (i : Fin 3) (h : ∀ l, l ≠ i → (Xᴴ * A * X) i l = 0 ∧ (Yᴴ * A * Y) i l = 0 ∧
      (Yᴴ * A * X) i l = 0 ∧ (Yᴴ * A * X) l i = 0) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  refine ml_lim A hA X Y hX hY c hc hc0 hXY hXA hYA _ fun e c' hH h1 g2 h3 h4 h5 _ => ?_
  refine (ml_dec_pos hd A hA X _ hX h1 c' h3 h4 g2 hXA hH i (fun l hl => (h l hl).1) ?_).trans ?_
  · intro l hl
    obtain ⟨a1, a2, a3, a4⟩ := h l hl
    have a5 : (Xᴴ * A * Y) i l = 0 := by
      have h6 : Xᴴ * A * Y = (Yᴴ * A * X)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
          Matrix.mul_assoc]
      rw [h6, conjTranspose_apply, a4, star_zero]
    unfold lkTilt
    rw [conjTranspose_mul, lkD_star, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul,
      ← Matrix.mul_assoc A, ← Matrix.mul_assoc _ (A * _), Matrix.mul_diagonal]
    have h7 : ((Y + ((|e| : ℝ) : ℂ) • X)ᴴ * (A * (Y + ((|e| : ℝ) : ℂ) • X))) i l = 0 := by
      have h8 : star ((|e| : ℝ) : ℂ) = ((|e| : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [conjTranspose_add, conjTranspose_smul, h8, ← Matrix.mul_assoc, Matrix.add_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, a1, a2, a3,
        a5, smul_zero, add_zero]
    rw [h7, zero_mul, mul_zero]
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 j) (sp_spread_nonneg A hA _)

end OMA.S_g_knyazev_argentati_sine.K3
