import WidomTree.Dat
import WidomTree.Cut

/-! Lagrange interpolation at the solutions of the equation. The coefficients are bounded and
holomorphic in the disc because the prescribed values agree to high order at the bad points. -/

open Set Filter Topology Polynomial Metric

namespace WidomTree

/-- All coefficients depend holomorphically on `v` in the disc. -/
def CoefDiff (p : ℂ → ℂ[X]) : Prop := ∀ i, DifferentiableOn ℂ (fun v => (p v).coeff i) (ball 0 1)

lemma CoefDiff.mul {p q : ℂ → ℂ[X]} (hp : CoefDiff p) (hq : CoefDiff q) :
    CoefDiff fun v => p v * q v := fun i => by
  simp only [coeff_mul]
  exact DifferentiableOn.fun_sum fun a _ => (hp a.1).mul (hq a.2)

lemma CoefDiff.const {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) : CoefDiff fun v => C (f v) :=
  fun i => by
    simp only [coeff_C]
    split_ifs
    · exact hf
    · exact differentiableOn_const _

lemma CoefDiff.sum {ι : Type*} (s : Finset ι) {p : ι → ℂ → ℂ[X]} (h : ∀ i ∈ s, CoefDiff (p i)) :
    CoefDiff fun v => ∑ i ∈ s, p i v := fun k => by
  simp only [finsetSum_coeff]
  exact DifferentiableOn.fun_sum fun i hi => h i hi k

lemma CoefDiff.prod {ι : Type*} (s : Finset ι) {p : ι → ℂ → ℂ[X]} (h : ∀ i ∈ s, CoefDiff (p i)) :
    CoefDiff fun v => ∏ i ∈ s, p i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoefDiff.const (f := fun _ => 1) (differentiableOn_const _)
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma CoefDiff.X_sub {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    CoefDiff fun v => X - C (f v) := fun i => by
  simp only [coeff_sub]
  exact (differentiableOn_const _).sub (CoefDiff.const hf i)

/-- Coefficients of a product of monic linear factors with bounded roots. -/
lemma coeff_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖a i‖ ≤ B) (k : ℕ) : ‖(∏ i ∈ s, (X - C (a i))).coeff k‖ ≤ (1 + B) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, coeff_one, Finset.card_empty, pow_zero]
    split_ifs <;> simp
  | insert j s hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj' := h j (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, sub_mul, coeff_sub, coeff_C_mul,
      pow_succ]
    have h1 : ‖(X * ∏ i ∈ s, (X - C (a i))).coeff k‖ ≤ (1 + B) ^ s.card := by
      rcases k with _ | k
      · rw [coeff_X_mul_zero, norm_zero]; positivity
      · rw [coeff_X_mul]; exact ih' k
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2 := mul_le_mul hj' (ih' k) (norm_nonneg _) hB
    linarith

lemma natDegree_lt_of {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (h : p.degree < (n : ℕ)) : p.natDegree < n := by
  by_cases h0 : p = 0
  · rw [h0, natDegree_zero]; exact hn
  · exact (natDegree_lt_iff_degree_lt h0).2 h

namespace Dat
variable {P : ℂ[X]} (D : Dat P)

lemma basis_eq (ω v : ℂ) : Lagrange.basis (U P) (fun ω => D.x ω v) ω
    = C ((∏ ω' ∈ (U P).erase ω, (D.x ω v - D.x ω' v))⁻¹) * ∏ ω' ∈ (U P).erase ω, (X - C (D.x ω' v)) := by
  classical
  rw [Lagrange.basis]
  simp only [Lagrange.basisDivisor]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]

/-- The interpolating polynomial of values `y ω` at the solutions over `v`. -/
noncomputable def ip (v : ℂ) (y : ℂ → ℂ) : ℂ[X] := Lagrange.interpolate (U P) (fun ω => D.x ω v) y

lemma ip_deg {v : ℂ} (hv : v ∈ D.dom) (y : ℂ → ℂ) : (D.ip v y).degree < (P.natDegree : ℕ) := by
  have := Lagrange.degree_interpolate_lt y (D.x_injOn hv)
  rwa [D.card_U] at this

lemma ip_node {v : ℂ} (hv : v ∈ D.dom) (y : ℂ → ℂ) {ω : ℂ} (hω : ω ∈ U P) :
    (D.ip v y).eval (D.x ω v) = y ω := by
  have h := Lagrange.eval_interpolate_at_node (v := fun ω => D.x ω v) y (D.x_injOn hv) hω
  rw [ip]; exact h

lemma ip_eq {v : ℂ} (hv : v ∈ D.dom) (y : ℂ → ℂ) {p : ℂ[X]} (hd : p.degree < (P.natDegree : ℕ))
    (h : ∀ ω ∈ U P, p.eval (D.x ω v) = y ω) : p = D.ip v y :=
  Lagrange.eq_interpolate_of_eval_eq y (D.x_injOn hv) (by rwa [D.card_U]) h

lemma coeff_le {v : ℂ} (hv : v ∈ D.dom) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ v y : ℂ, ‖v‖ ≤ 1 → Sol P v y → ‖y‖ ≤ B) {y : ℂ → ℂ} {c : ℂ} (hc : ‖c‖ ≤ 1) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ ω ∈ U P, ‖y ω - c‖ ≤ K * ∏ j, ‖1 - D.κ j * v ^ P.natDegree‖) (i : ℕ) :
    ‖(D.ip v y).coeff i‖ ≤ 1 + P.natDegree * (K / D.c * (1 + B) ^ P.natDegree) := by
  have hcd : (C c : ℂ[X]).degree < (P.natDegree : ℕ) :=
    degree_C_le.trans_lt (by exact_mod_cast D.one_le)
  have e : D.ip v y = C c + D.ip v fun ω => y ω - c := by
    refine (D.ip_eq hv y ((degree_add_le _ _).trans_lt (max_lt hcd (D.ip_deg hv _))) fun ω hω => ?_).symm
    rw [eval_add, eval_C, D.ip_node hv _ hω]; ring
  rw [e, coeff_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [coeff_C]; split_ifs
    · exact hc
    · simp
  · rw [ip, Lagrange.interpolate_apply, finsetSum_coeff]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ω ∈ U P, ‖(C (y ω - c) * Lagrange.basis (U P) (fun ω => D.x ω v) ω).coeff i‖
        ≤ K / D.c * (1 + B) ^ P.natDegree := fun ω hω => by
      rw [coeff_C_mul, D.basis_eq, coeff_C_mul, norm_mul, norm_mul, ← mul_assoc,
        ← D.homD_node hv hω, norm_inv]
      have hsol := D.x_sol (D.mem_U.1 hω) hv
      have hlow := D.low v _ hv.1 hsol
      have hG := D.dom_pos hv
      set G := ∏ j, ‖1 - D.κ j * v ^ P.natDegree‖
      have hpos : 0 < ‖homD P v (D.x ω v)‖ := (mul_pos D.hc hG).trans_le hlow
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (div_nonneg hK0 D.hc.le)
      · rw [← div_eq_mul_inv, div_le_div_iff₀ hpos D.hc]
        have h1 := mul_le_mul_of_nonneg_right (hK ω hω) D.hc.le
        have h2 := mul_le_mul_of_nonneg_left hlow hK0
        linarith
      · refine (coeff_prod_le _ _ (by linarith) (fun ω' hω' => ?_) i).trans
          (pow_le_pow_right₀ (by linarith) ?_)
        · exact hB v _ hv.1 (D.x_sol (D.mem_U.1 (Finset.mem_of_mem_erase hω')) hv)
        · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans D.card_U.le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, D.card_U, nsmul_eq_mul]

lemma ip_coefDiff {y : ℂ → ℂ → ℂ} (hy : ∀ ω ∈ U P, DifferentiableOn ℂ (y ω) (ball 0 1)) :
    CoefDiff fun v => D.ip v fun ω => y ω v := by
  simp only [ip, Lagrange.interpolate_apply, D.basis_eq]
  refine CoefDiff.sum _ fun ω hω => (CoefDiff.const (hy ω hω)).mul (CoefDiff.mul (CoefDiff.const ?_) ?_)
  · refine DifferentiableOn.inv (DifferentiableOn.fun_finsetProd fun ω' hω' => ?_) fun v hv => ?_
    · exact (D.x_diff (D.mem_U.1 hω)).sub (D.x_diff (D.mem_U.1 (Finset.mem_of_mem_erase hω')))
    · refine Finset.prod_ne_zero_iff.2 fun ω' hω' h0 => Finset.ne_of_mem_erase hω' ?_
      exact (D.x_inj (D.mem_U.1 hω) (D.mem_U.1 (Finset.mem_of_mem_erase hω')) (D.ball_sub hv)
        (sub_eq_zero.1 h0)).symm
  · exact CoefDiff.prod _ fun ω' hω' =>
      CoefDiff.X_sub (D.x_diff (D.mem_U.1 (Finset.mem_of_mem_erase hω')))

/-- The coefficient functions of the trial polynomials. -/
theorem exists_coef {r : ℕ} (hr : r < P.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (H i) (ball 0 1)) ∧
      (∀ i, H i 0 = if i = r then 1 else 0) ∧
      (∀ i, ∀ ω ∈ U P, ∀ v ∈ ball (0 : ℂ) 1, H i (ω * v) * ω ^ i = ω ^ r * H i v) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ v ∈ ball (0 : ℂ) 1, ‖H i v‖ ≤ K) ∧
      ∀ v ∈ ball (0 : ℂ) 1, ∀ ω ∈ U P,
        ‖∑ i ∈ Finset.range P.natDegree, H i v * D.x ω v ^ i‖ ≤ 1 + ε := by
  obtain ⟨S, hSd, hS0, hSn, C0, hC0, hS⟩ := exists_corr D.one_le D.hn D.κ D.hκ r hε
  obtain ⟨B, hB1, hB⟩ := D.exists_bound
  let y : ℂ → ℂ → ℂ := fun ω v => ω⁻¹ ^ r * Complex.exp (S (ω * v))
  have hrot : ∀ {ω v : ℂ}, ω ∈ U P → v ∈ ball (0 : ℂ) 1 → ω * v ∈ ball (0 : ℂ) 1 := fun hω hv => by
    rw [mem_ball_zero_iff] at hv ⊢
    rwa [norm_mul, D.norm_root (D.mem_U.1 hω), one_mul]
  refine ⟨fun i v => (D.ip v fun ω => y ω v).coeff i, ?_, ?_, ?_, ?_, ?_⟩
  · refine D.ip_coefDiff fun ω hω => (differentiableOn_const _).mul (DifferentiableOn.cexp ?_)
    exact hSd.comp (by fun_prop) fun v hv => hrot hω hv
  · intro i
    have : (X ^ r : ℂ[X]) = D.ip 0 fun ω => y ω 0 := by
      refine D.ip_eq D.zero_mem _ ?_ fun ω hω => ?_
      · rw [degree_X_pow]; exact_mod_cast hr
      · simp [y, x, D.zero, hS0]
    simp only [← this, coeff_X_pow]
  · intro i ω hω v hv
    have hω1 := D.mem_U.1 hω
    have hω0 := D.root_ne hω1
    have hv' := D.ball_sub hv
    have hωv := D.ball_sub (hrot hω hv)
    have e : (D.ip (ω * v) fun ω' => y ω' (ω * v)).comp (C ω * X)
        = C (ω ^ r) * D.ip v fun ω' => y ω' v := by
      have h1 : C (ω ^ r) * (D.ip v fun ω' => y ω' v) = D.ip v fun ω' => ω ^ r * y ω' v := by
        refine D.ip_eq hv' _ ?_ fun ω' hω' => ?_
        · rw [degree_C_mul (pow_ne_zero r hω0)]; exact D.ip_deg hv' _
        · rw [eval_mul, eval_C, D.ip_node hv' _ hω']
      rw [h1]
      refine D.ip_eq hv' _ ?_ fun ω' hω' => ?_
      · refine lt_of_le_of_lt ?_ (D.ip_deg hωv fun ω' => y ω' (ω * v))
        refine (degree_le_iff_coeff_zero _ _).2 fun m hm => ?_
        rw [comp_C_mul_X_coeff, coeff_eq_zero_of_degree_lt hm, zero_mul]
      · have hω'1 := D.mem_U.1 hω'
        have hω'0 := D.root_ne hω'1
        have hq : ω' * ω⁻¹ ∈ U P := D.mem_U.2 (by rw [mul_pow, inv_pow, hω1, hω'1]; simp)
        have hx : ω * D.x ω' v = D.x (ω' * ω⁻¹) (ω * v) := by
          simp only [x]
          rw [show ω' * ω⁻¹ * (ω * v) = ω' * v by field_simp]
          field_simp
        rw [eval_comp, eval_mul, eval_C, eval_X, hx, D.ip_node hωv _ hq]
        simp only [y]
        rw [show ω' * ω⁻¹ * (ω * v) = ω' * v by field_simp, mul_inv, inv_inv, mul_pow]
        ring
    have := congrArg (fun p => p.coeff i) e
    simpa only [comp_C_mul_X_coeff, coeff_C_mul] using this
  · refine ⟨1 + P.natDegree * (C0 / D.c * (1 + B) ^ P.natDegree), ?_, fun i v hv => ?_⟩
    · have := div_nonneg hC0 D.hc.le
      positivity
    · obtain ⟨c, hc1, hc⟩ := hS v (by simpa using hv)
      exact D.coeff_le (D.ball_sub hv) hB1 hB hc1 hC0 (fun ω hω => hc ω (D.mem_U.1 hω)) i
  · intro v hv ω hω
    have hv' := D.ball_sub hv
    have h := D.ip_node hv' (fun ω => y ω v) hω
    rw [eval_eq_sum_range' (natDegree_lt_of (by have := D.one_le; omega) (D.ip_deg hv' _))] at h
    rw [h]
    simp only [y]
    rw [norm_mul, norm_pow, norm_inv, D.norm_root (D.mem_U.1 hω), inv_one, one_pow, one_mul]
    exact hSn _ (by simpa using hrot hω hv)

end Dat

end WidomTree
