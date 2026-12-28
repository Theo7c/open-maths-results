import MSM.Est

/-! Theorem D and its corollary: every run fails, and runs exist. -/

namespace MSM

open Matrix

variable {p k : ℕ}

/-- A run exists. -/
theorem run_exists (G : Good p k) (fused : Bool) : Nonempty (Run p fused (A₀ k) (u₀ p k) v₀ (b₀ p k)) := by
  have hf := gepp_upper_exists (p := p) (A := A₀ k) A_upper A_diag (isFloat_A G.a) 3 le_rfl
  obtain ⟨y, hy⟩ := isSolve_exists (p := p) 1 (A₀ k) (b₀ p k)
  obtain ⟨z, hz⟩ := isSolve_exists (p := p) 1 (A₀ k) (u₀ p k)
  obtain ⟨α, hα⟩ := FlSum.exists p (prods p v₀ y) (by rw [prods3]; simp)
  obtain ⟨β, hβ⟩ := FlSum.exists p (1 ::ₘ prods p v₀ z) (by simp)
  obtain ⟨w, hw⟩ := isSolve_exists (p := p) 1 (A₀ k)
    (fun i => fl p (b₀ p k i - fl p (u₀ p k i * fl p (α / β))))
  obtain ⟨s, hs⟩ := FlSum.exists p (-fl p (α / β) ::ₘ prods p v₀ w) (by simp)
  exact ⟨⟨1, A₀ k, y, z, _, w, _, α, β, _, s, _, hf, hy, hz, hα, hβ, rfl, fun _ => rfl, hw, hs, rfl,
    fun _ => rfl⟩⟩

theorem mK_eq : (2 : ℝ) ^ (3 * (k : ℤ) - p) = mm p k * KK k := by
  unfold mm KK; rw [← zpow_add₀ two_ne_zero]; congr 1; ring
theorem X_eq : (2 : ℝ) ^ (5 * (k : ℤ) - 2 * p) = mm p k * mm p k * KK k := by
  unfold mm KK; rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; ring

/-- What is needed of the computed solution, stored or fused. -/
theorem run_x (G : Good p k) {fused : Bool} (R : Run p fused (A₀ k) (u₀ p k) v₀ (b₀ p k)) :
    26 * (mm p k * mm p k * KK k) < R.x 2 ∧
    (if fused then 1 / 67 else 1 / 23) * (mm p k * sg p k) < omegaS (A₀ k) (u₀ p k) v₀ (b₀ p k) R.x := by
  obtain ⟨-, -, hβ, q, t, T, F⟩ := run_facts G R
  have P := G.rel
  have mp := P.mpos; have sp := P.spos; have m16 := P.m16; have ep := P.epos
  have ms : 0 < mm p k * sg p k := mul_pos mp sp
  have hX := P.X1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := F.Ts G
  cases fused with
  | false =>
    have hx : ∀ i, R.x i = fl p (R.w i - fl p (R.z i * R.θ₁)) := R.step78
    obtain ⟨x0, x1, x2⟩ := F.stored G
    rw [← hx] at x0 x1 x2
    refine ⟨by rw [x2]; exact a4, ?_⟩
    refine F.resid G (a := 16) (g := 0) x0 x2 ?_ ?_ le_rfl (by norm_num) (by norm_num)
    · rw [x1, x2]; linarith
    · rw [x1, abs_le]; constructor <;> linarith
  | true =>
    have hx : ∀ i, R.x i = fl p (R.w i - R.z i * R.θ₁) := R.step78
    obtain ⟨x0, x1, x2⟩ := F.fma G
    rw [← hx] at x0 x1 x2
    have e1 : eps p * (T * KK k - t * KK k) ≤ 41.2 * (mm p k * (mm p k * sg p k)) := by
      have := mul_le_mul_of_nonneg_left a5.le ep.le
      have e : eps p * (41.2 * (mm p k * mm p k * KK k)) = 41.2 * (mm p k * (mm p k * sg p k)) := by
        rw [← P.eK]; ring
      linarith
    have e2 : mm p k * (mm p k * sg p k) ≤ 1 / 16 * (mm p k * sg p k) :=
      mul_le_mul_of_nonneg_right (by linarith) ms.le
    obtain ⟨c1, c2⟩ := abs_le.1 x1
    refine ⟨by rw [x2]; exact a4, ?_⟩
    refine F.resid G (a := 9) (g := 41.2) x0 x2 ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · rw [x2]; linarith
    · rw [abs_le]; constructor <;> linarith

theorem theoremD : TheoremD := by
  intro p k ha hb hc
  have G : Good p k := ⟨ha, hb, hc⟩
  have P := G.rel
  refine ⟨⟨isFloat_A ha, isFloat_u ha, isFloat_v ha, isFloat_b ha, A_unit P, B_unit P⟩, B_e1, cond_lt P, condA_lt P,
    fun fused => ⟨run_exists G fused, fun R => ?_⟩⟩
  obtain ⟨-, -, hβ, q, t, T, F⟩ := run_facts G R
  obtain ⟨h1, h2⟩ := run_x G R
  have h3 := h1.trans_le (relErr_ge P R.x)
  refine ⟨F.solves G, hβ, by rw [X_eq]; exact h3, ?_, ?_, omegaS_le_omega _ _ _ _ _ b_pos⟩
  · have hc := mul_pos P.epos (cond_pos P)
    have mK : 0 < mm p k * KK k := mul_pos P.mpos P.Kpos
    rw [mK_eq, lt_div_iff₀ hc]
    have := mul_lt_mul_of_pos_left (cond_lt P) mK
    linarith
  · rw [mK_eq, mul_assoc, show mm p k * KK k * eps p = mm p k * sg p k by rw [← P.eK]; ring]
    exact h2

end MSM
