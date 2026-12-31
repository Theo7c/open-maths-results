import TCHSH.Final
import TCHSH.Extract
import TCHSH.Reduction
/-! **Conjecture 1 of arXiv:1902.00870**, from the operator inequality and the reduction to qubit blocks. -/
open Matrix Real
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace TCHSH

/-! ### The extraction channels on one block -/

theorem Γ_facts (x : ℝ) : (Γ x)ᴴ = Γ x ∧ Γ x * Γ x = 1 := by
  unfold Γ; split_ifs <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem g_bounds {x : ℝ} (h : x ∈ Set.Icc 0 (π / 2)) : 0 ≤ 1 + g x ∧ 0 ≤ 1 - g x := by
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos])
  have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.1, pi_pos]) h.2
  have e := sin_sq_add_cos_sq x
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have r0 := Real.sqrt_nonneg 2
  have lo : 1 ≤ sin x + cos x := by nlinarith
  have hi : sin x + cos x ≤ √2 := by nlinarith [sq_nonneg (sin x - cos x)]
  unfold g; constructor
  · have : 0 ≤ (1 + √2) * (sin x + cos x - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  · nlinarith

theorem h_mem {α b : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) (hb : b ∈ Set.Icc 0 (π / 2)) : h α b ∈ Set.Icc 0 (π / 2) := by
  have p := pi_pos
  have b0 : 0 < bStar α := arcsin_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
  have b1 : bStar α < π / 2 := arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' one_pos).mpr (by nlinarith [sq_nonneg α]))
  unfold h; split_ifs with c
  · have d0 : 0 ≤ b / bStar α := div_nonneg hb.1 b0.le
    have d1 : b / bStar α ≤ 1 := (div_le_one b0).mpr c
    constructor <;> nlinarith
  · have hp : 0 < π - 2 * bStar α := by linarith
    have d0 : 0 ≤ (π - 2 * b) / (π - 2 * bStar α) := div_nonneg (by linarith [hb.2]) hp.le
    have d1 : (π - 2 * b) / (π - 2 * bStar α) ≤ 1 := (div_le_one hp).mpr (by linarith)
    constructor <;> nlinarith

/-- the two Kraus operators of the dephasing channel -/
def dph (x : ℝ) (e : Fin 2) : M2 := if e = 0 then (√((1 + g x) / 2) : ℂ) • 1 else (√((1 - g x) / 2) : ℂ) • Γ x

theorem dph_h (x : ℝ) (e : Fin 2) : (dph x e)ᴴ = dph x e := by
  unfold dph; split_ifs <;> simp [conjTranspose_smul, (Γ_facts x).1]

theorem dph_sum {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) {m : Type*} [Fintype m] (f : M2 →ₗ[ℂ] M2 →ₗ[ℂ] Matrix m m ℂ) :
    ∑ e, f (dph x e) (dph x e) = ((1 + g x) / 2 : ℂ) • f 1 1 + ((1 - g x) / 2 : ℂ) • f (Γ x) (Γ x) := by
  obtain ⟨a, b⟩ := g_bounds hx
  have e1 : (√((1 + g x) / 2) : ℂ) * (√((1 + g x) / 2) : ℂ) = (1 + g x) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have e2 : (√((1 - g x) / 2) : ℂ) * (√((1 - g x) / 2) : ℂ) = (1 - g x) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  rw [Fin.sum_univ_two]
  simp only [dph, if_true, one_ne_zero, if_false, map_smul, LinearMap.smul_apply, smul_smul, e1, e2]

theorem dph_one {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : ∑ e, dph x e * dph x e = 1 := by
  have := dph_sum hx (LinearMap.mul ℂ M2)
  simp only [LinearMap.mul_apply'] at this
  rw [this, (Γ_facts x).2, Matrix.one_mul, ← add_smul]
  rw [show ((1 + g x) / 2 + (1 - g x) / 2 : ℂ) = 1 by ring, one_smul]

theorem K_eq {α a b : ℝ} (ha : a ∈ Set.Icc 0 (π / 2)) (hb : h α b ∈ Set.Icc 0 (π / 2)) :
    K α a b = ∑ e, ∑ f, (dph a e ⊗ₖ dph (h α b) f) * Φ α * (dph a e ⊗ₖ dph (h α b) f) := by
  have hB : ΛB (h α b) (Φ α) = ∑ f, ((1 : M2) ⊗ₖ dph (h α b) f) * Φ α * ((1 : M2) ⊗ₖ dph (h α b) f) := by
    have := dph_sum hb (LinearMap.mk₂ ℂ (fun x y : M2 => ((1 : M2) ⊗ₖ x) * Φ α * ((1 : M2) ⊗ₖ y))
      (by intros; rw [kronecker_add, Matrix.add_mul, Matrix.add_mul]) (by intros; rw [kronecker_smul, Matrix.smul_mul, Matrix.smul_mul])
      (by intros; rw [kronecker_add, Matrix.mul_add]) (by intros; rw [kronecker_smul, Matrix.mul_smul]))
    simp only [LinearMap.mk₂_apply] at this
    rw [this, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]; rfl
  have hA : ∀ ρ : M4, ΛA a ρ = ∑ e, (dph a e ⊗ₖ (1 : M2)) * ρ * (dph a e ⊗ₖ (1 : M2)) := by
    intro ρ
    have := dph_sum ha (LinearMap.mk₂ ℂ (fun x y : M2 => (x ⊗ₖ (1 : M2)) * ρ * (y ⊗ₖ (1 : M2)))
      (by intros; rw [add_kronecker, Matrix.add_mul, Matrix.add_mul]) (by intros; rw [smul_kronecker, Matrix.smul_mul, Matrix.smul_mul])
      (by intros; rw [add_kronecker, Matrix.mul_add]) (by intros; rw [smul_kronecker, Matrix.mul_smul]))
    simp only [LinearMap.mk₂_apply] at this
    rw [this, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]; rfl
  unfold K; rw [hA, hB]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have k1 : (dph a e ⊗ₖ (1 : M2)) * ((1 : M2) ⊗ₖ dph (h α b) f) = dph a e ⊗ₖ dph (h α b) f := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have k2 : ((1 : M2) ⊗ₖ dph (h α b) f) * (dph a e ⊗ₖ (1 : M2)) = dph a e ⊗ₖ dph (h α b) f := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc _ = ((dph a e ⊗ₖ (1 : M2)) * ((1 : M2) ⊗ₖ dph (h α b) f)) * Φ α * (((1 : M2) ⊗ₖ dph (h α b) f) * (dph a e ⊗ₖ (1 : M2))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [k1, k2]

/-! ### Putting the blocks together -/

variable {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

theorem sum_kron {ι κ : Type*} [Fintype ι] [Fintype κ] (V : ι → Matrix (Fin 2) n ℂ) (V' : κ → Matrix (Fin 2) p ℂ) (B : ι → M2) (B' : κ → M2) :
    ∑ i, ∑ j, (V i ⊗ₖ V' j)ᴴ * (B i ⊗ₖ B' j) * (V i ⊗ₖ V' j) = (∑ i, (V i)ᴴ * B i * V i) ⊗ₖ (∑ j, (V' j)ᴴ * B' j * V' j) := by
  have e : ∀ i j, (V i ⊗ₖ V' j)ᴴ * (B i ⊗ₖ B' j) * (V i ⊗ₖ V' j) = ((V i)ᴴ * B i * V i) ⊗ₖ ((V' j)ᴴ * B' j * V' j) := by
    intro i j; rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [e]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul_sum]

/-- **The bound is reached by explicit local channels.** -/
theorem exists_channels {α β : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) {ρ : Matrix (n × p) (n × p) ℂ} (hρ : IsState ρ)
    {A0 A1 : Matrix n n ℂ} {B0 B1 : Matrix p p ℂ} (a0 : IsObservable A0) (a1 : IsObservable A1) (b0 : IsObservable B0) (b1 : IsObservable B1)
    (hβ : (bellOp α A0 A1 B0 B1 * ρ).trace = β) (u v : QubitBasis) :
    ∃ f ∈ reachable ρ (target α u v), s α * β + μ α ≤ f := by
  obtain ⟨ι, _, V, a, ha, V1, V2, V3⟩ := dec_all a0 a1
  obtain ⟨κ, _, V', b, hb, W1, W2, W3⟩ := dec_all b0 b1
  have hhb := fun j => h_mem h0 h2 (hb j)
  -- local unitaries between the two forms of the target
  obtain ⟨UA, hUA⟩ : ∃ UA, UA = Bs u * BAᴴ := ⟨_, rfl⟩
  obtain ⟨UB, hUB⟩ : ∃ UB, UB = Bs v * BBᴴ := ⟨_, rfl⟩
  have uA : UAᴴ * UA = 1 := by
    rw [hUA, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Bs u), Bs_unitary, Matrix.one_mul]
    exact mul_eq_one_comm.mp BA_unitary
  have uB : UBᴴ * UB = 1 := by
    rw [hUB, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Bs v), Bs_unitary, Matrix.one_mul]
    exact mul_eq_one_comm.mp BB_unitary
  have tgt : target α u v = (UA ⊗ₖ UB) * Φ α * (UA ⊗ₖ UB)ᴴ := by
    have e : (UA ⊗ₖ UB) * (BA ⊗ₖ BB) = Bs u ⊗ₖ Bs v := by
      rw [← mul_kronecker_mul, hUA, hUB, Matrix.mul_assoc, Matrix.mul_assoc, BA_unitary, BB_unitary, Matrix.mul_one, Matrix.mul_one]
    rw [Φ_eq h0 h2, target_eq, ← e, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have uu : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, uA, uB, one_kronecker_one]
  have back : (UA ⊗ₖ UB)ᴴ * target α u v * (UA ⊗ₖ UB) = Φ α := by
    rw [tgt]
    calc _ = ((UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB)) * Φ α * ((UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [uu, Matrix.one_mul, Matrix.mul_one]
  -- the channels
  have isCh : ∀ {k τ : Type} [Fintype k] [DecidableEq k] [Fintype τ] (F : τ → Matrix (Fin 2) k ℂ) (x : τ → ℝ) (U : M2), (∀ i, x i ∈ Set.Icc 0 (π / 2)) →
      Uᴴ * U = 1 → ∑ i, (F i)ᴴ * F i = 1 → IsChannel (kraus fun i : τ × Fin 2 => U * dph (x i.1) i.2 * F i.1) := by
    intro k τ _ _ _ F x U hx hU hF
    refine kraus_isChannel _ ?_
    rw [Fintype.sum_prod_type, ← hF]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = ∑ e, (F i)ᴴ * (dph (x i) e * dph (x i) e) * F i := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [conjTranspose_mul, dph_h]
          calc _ = (F i)ᴴ * dph (x i) e * (Uᴴ * U) * dph (x i) e * F i := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, dph_one (hx i), Matrix.mul_one]
  have cA := isCh V a UA ha uA V1
  have cB := isCh V' (fun j => h α (b j)) UB hhb uB W1
  refine ⟨_, ⟨_, _, cA, cB, rfl⟩, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, ∑ j, (V i ⊗ₖ V' j)ᴴ * K α (a i) (b j) * (V i ⊗ₖ V' j) := ⟨_, rfl⟩
  -- the overlap is `tr(G ρ)`
  have fid := fidelity_pure (tensorMap_state cA cB hρ).psd (targetKet_unit α u v)
  change ((fidelity _ (target α u v) : ℝ) : ℂ) = (_ * target α u v).trace at fid
  have ov : (tensorMap (kraus fun i : ι × Fin 2 => UA * dph (a i.1) i.2 * V i.1) (kraus fun j : κ × Fin 2 => UB * dph (h α (b j.1)) j.2 * V' j.1) ρ
      * target α u v).trace = (G * ρ).trace := by
    have t : ∀ (i : ι) (j : κ) (e f : Fin 2),
        (((UA * dph (a i) e * V i) ⊗ₖ (UB * dph (h α (b j)) f * V' j)) * ρ * ((UA * dph (a i) e * V i) ⊗ₖ (UB * dph (h α (b j)) f * V' j))ᴴ * target α u v).trace
        = ((V i ⊗ₖ V' j)ᴴ * ((dph (a i) e ⊗ₖ dph (h α (b j)) f) * Φ α * (dph (a i) e ⊗ₖ dph (h α (b j)) f)) * (V i ⊗ₖ V' j) * ρ).trace := by
      intro i j e f
      have k : (UA * dph (a i) e * V i) ⊗ₖ (UB * dph (h α (b j)) f * V' j) = (UA ⊗ₖ UB) * (dph (a i) e ⊗ₖ dph (h α (b j)) f) * (V i ⊗ₖ V' j) := by
        rw [mul_kronecker_mul, mul_kronecker_mul]
      have kh : (dph (a i) e ⊗ₖ dph (h α (b j)) f)ᴴ = dph (a i) e ⊗ₖ dph (h α (b j)) f := by rw [conjTranspose_kronecker, dph_h, dph_h]
      rw [Matrix.mul_assoc (_ * ρ), Matrix.trace_mul_comm, ← Matrix.mul_assoc, k, ← back, conjTranspose_mul, conjTranspose_mul, kh]
      simp only [Matrix.mul_assoc]
    rw [tensorMap_kraus, hG]
    simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.trace_sum, t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [K_eq (ha i) (hhb j)]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  -- the operator inequality, block by block
  have low : (G - (s α : ℂ) • bellOp α A0 A1 B0 B1 - (μ α : ℂ) • 1).PosSemidef := by
    have one : ∑ i, ∑ j, (V i ⊗ₖ V' j)ᴴ * (V i ⊗ₖ V' j) = 1 := by
      have := sum_kron V V' (fun _ => 1) (fun _ => 1)
      simp only [one_kronecker_one, Matrix.mul_one, V1, W1] at this; exact this
    have w : ∑ i, ∑ j, (V i ⊗ₖ V' j)ᴴ * W α (a i) (b j) * (V i ⊗ₖ V' j) = bellOp α A0 A1 B0 B1 := by
      have t1 := sum_kron V V' (fun i => obs0 (a i)) (fun _ => 1)
      have t2 := sum_kron V V' (fun i => obs0 (a i)) (fun j => obs0 (b j) + obs1 (b j))
      have t3 := sum_kron V V' (fun i => obs1 (a i)) (fun j => obs0 (b j) - obs1 (b j))
      simp only [Matrix.mul_one, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        V2, V3, W1, W2, W3] at t1 t2 t3
      unfold bellOp
      rw [← t1, ← t2, ← t3]
      simp only [W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    have : G - (s α : ℂ) • bellOp α A0 A1 B0 B1 - (μ α : ℂ) • 1 =
        ∑ i, ∑ j, (V i ⊗ₖ V' j)ᴴ * (K α (a i) (b j) - (s α : ℂ) • W α (a i) (b j) - (μ α : ℂ) • 1) * (V i ⊗ₖ V' j) := by
      rw [hG, ← w, ← one]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, Matrix.mul_one]
    rw [this]
    exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ => (operatorInequality α _ _ h0 h2 (ha i) (hb j)).conjTranspose_mul_mul_same _
  have fin := trace_mul_psd low hρ.psd
  rw [Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_smul, hρ.tr, hβ, ← ov, ← fid] at fin
  have fin' : (0 : ℂ) ≤ ((fidelity (tensorMap (kraus fun i : ι × Fin 2 => UA * dph (a i.1) i.2 * V i.1) (kraus fun j : κ × Fin 2 => UB * dph (h α (b j.1)) j.2 * V' j.1) ρ)
      (target α u v) - s α * β - μ α : ℝ) : ℂ) := by push_cast; simpa using fin
  have := Complex.zero_le_real.mp fin'
  linarith

theorem reachable_le {α : ℝ} {ρ : Matrix (n × p) (n × p) ℂ} (hρ : IsState ρ) (u v : QubitBasis) {f : ℝ} (hf : f ∈ reachable ρ (target α u v)) : f ≤ 1 := by
  obtain ⟨ΛA, ΛB, hA, hB, rfl⟩ := hf
  exact overlap_le (tensorMap_state hA hB hρ) (targetKet_unit α u v)

/-- **Conjecture 1 of arXiv:1902.00870 holds.** -/
theorem conjecture1 : Conjecture1 := by
  intro n p _ _ _ _ α β ρ A0 A1 B0 B1 u v h0 h2 hρ a0 a1 b0 b1 hβ
  obtain ⟨f, hf, hle⟩ := exists_channels h0 h2 hρ a0 a1 b0 b1 hβ u v
  exact hle.trans (le_csSup ⟨1, fun _ => reachable_le hρ u v⟩ hf)

/-- the maximal violation `√(8+2α²)` forces extractability exactly 1 -/
theorem extractability_max {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) {ρ : Matrix (n × p) (n × p) ℂ} (hρ : IsState ρ)
    {A0 A1 : Matrix n n ℂ} {B0 B1 : Matrix p p ℂ} (a0 : IsObservable A0) (a1 : IsObservable A1) (b0 : IsObservable B0) (b1 : IsObservable B1)
    (hβ : (bellOp α A0 A1 B0 B1 * ρ).trace = (√(8 + 2 * α ^ 2) : ℝ)) (u v : QubitBasis) : extractability ρ (target α u v) = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, -⟩ := exists_channels h0 h2 hρ a0 a1 b0 b1 hβ u v
    exact csSup_le ⟨f, hf⟩ fun _ => reachable_le hρ u v
  · have := conjecture1 n p α _ ρ A0 A1 B0 B1 u v h0 h2 hρ a0 a1 b0 b1 hβ
    unfold μ q at this; linarith

/-! ### The same statement for measurement operators, and non-vacuity -/

/-- a two-outcome measurement -/
structure IsMeasurement (P : Fin 2 → Matrix n n ℂ) : Prop where
  psd : ∀ a, (P a).PosSemidef
  sum : ∑ a, P a = 1

theorem IsMeasurement.observable {P : Fin 2 → Matrix n n ℂ} (h : IsMeasurement P) : IsObservable (P 0 - P 1) := by
  have s := h.sum
  rw [Fin.sum_univ_two] at s
  have two : ∀ a, ((2 : ℂ) • P a).PosSemidef := fun a => (h.psd a).smul (by norm_num)
  refine ⟨(h.psd 0).isHermitian.sub (h.psd 1).isHermitian, ?_, ?_⟩
  · convert two 1 using 1; rw [← s, two_smul]; abel
  · convert two 0 using 1; rw [← s, two_smul]; abel

/-- every observable comes from a measurement -/
theorem IsObservable.measurement {A : Matrix n n ℂ} (h : IsObservable A) :
    IsMeasurement ![(1 / 2 : ℂ) • (1 + A), (1 / 2 : ℂ) • (1 - A)] where
  psd a := by
    have := half_nonneg
    fin_cases a
    · exact h.neg_one_le.smul this
    · exact h.le_one.smul this
  sum := by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module

/-- Conjecture 1 for general two-outcome measurements `P x a` and `R y b` -/
theorem conjecture1_measurements {α β : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) {ρ : Matrix (n × p) (n × p) ℂ} (hρ : IsState ρ)
    {P : Fin 2 → Fin 2 → Matrix n n ℂ} {R : Fin 2 → Fin 2 → Matrix p p ℂ} (hP : ∀ x, IsMeasurement (P x)) (hR : ∀ y, IsMeasurement (R y))
    (hβ : (bellOp α (P 0 0 - P 0 1) (P 1 0 - P 1 1) (R 0 0 - R 0 1) (R 1 0 - R 1 1) * ρ).trace = β) (u v : QubitBasis) :
    s α * β + μ α ≤ extractability ρ (target α u v) :=
  conjecture1 n p α β ρ _ _ _ _ u v h0 h2 hρ (hP 0).observable (hP 1).observable (hR 0).observable (hR 1).observable hβ

theorem obs_facts (x : ℝ) : IsObservable (obs0 x) ∧ IsObservable (obs1 x) := by
  have key : ∀ A : M2, Aᴴ = A → A * A = 1 → IsObservable A := by
    intro A hA h1
    have hp := half_nonneg
    refine ⟨hA, ?_, ?_⟩
    · convert (posSemidef_conjTranspose_mul_self (1 - A)).smul hp using 1
      rw [conjTranspose_sub, conjTranspose_one, hA, sub_mul, mul_sub, mul_sub, h1, one_mul, one_mul, mul_one]; module
    · convert (posSemidef_conjTranspose_mul_self (1 + A)).smul hp using 1
      rw [conjTranspose_add, conjTranspose_one, hA, add_mul, mul_add, mul_add, h1, one_mul, one_mul, mul_one]; module
  have e : ((sin x : ℝ) : ℂ) ^ 2 + ((cos x : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast sin_sq_add_cos_sq x
  have e1 : ((sin x : ℝ) : ℂ) * ((sin x : ℝ) : ℂ) + ((cos x : ℝ) : ℂ) * ((cos x : ℝ) : ℂ) = 1 := by linear_combination e
  constructor <;> refine key _ ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [obs0, obs1, X, Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    first | ring1 | linear_combination e1

theorem Φ_state {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) : IsState (Φ α) := by
  refine ⟨?_, trace_Φ α⟩
  rw [Φ_eq h0 h2]; exact (posSemidef_vecMulVec_self_star _).mul_mul_conjTranspose_same _

/-- the target state reaches the maximal violation at the angles `π/4` and `b*` -/
theorem max_violation {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) :
    (bellOp α (obs0 (π / 4)) (obs1 (π / 4)) (obs0 (bStar α)) (obs1 (bStar α)) * Φ α).trace = (√(8 + 2 * α ^ 2) : ℝ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = √(4 + α ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have rr : r ^ 2 = 4 + α ^ 2 := by rw [hr]; exact Real.sq_sqrt (by positivity)
  obtain ⟨t, ht⟩ : ∃ t, t = √(4 - α ^ 2) := ⟨_, rfl⟩
  have tt : t ^ 2 = 4 - α ^ 2 := by rw [ht]; exact Real.sq_sqrt (by nlinarith)
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have w0 : (0 : ℝ) < √2 := by positivity
  have ww : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sb : sin (bStar α) = t / (2 * √2) := by
    rw [bStar, sin_arcsin (by linarith [Real.sqrt_nonneg ((4 - α ^ 2) / 8)]) (Real.sqrt_le_one.mpr (by nlinarith))]
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]; field_simp; nlinarith
  have cb : cos (bStar α) = r / (2 * √2) := by
    rw [bStar, cos_arcsin, Real.sq_sqrt (by nlinarith)]
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]; field_simp; nlinarith
  have c1 : √(2 * α ^ 2 / (4 + α ^ 2)) = √2 * α / r := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; field_simp; rw [ww, rr]; ring
  have c2 : √((4 - α ^ 2) / (4 + α ^ 2)) = t / r := by
    rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg (by nlinarith) (by positivity)) (by positivity)]; field_simp; nlinarith
  have qq : √(8 + 2 * α ^ 2) = √2 * r := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; nlinarith
  have val : √2 * r = α * (√2 * α / r) + 2 * (r / (2 * √2)) + 2 * (t / r) * (t / (2 * √2)) := by
    field_simp; nlinarith
  have w1 : (1 / (√2 : ℝ) : ℝ) = √2 / 2 := by field_simp; exact ww.symm
  have w1' : (1 / ((√2 : ℝ) : ℂ)) = ((√2 / 2 : ℝ) : ℂ) := by rw [← w1]; push_cast; rfl
  rw [qq, val]
  unfold bellOp Φ obs0 obs1
  rw [sb, cb, c1, c2, cos_pi_div_four, sin_pi_div_four, w1']
  generalize √2 * α / r = C
  generalize t / r = S
  generalize r / (2 * √2) = x
  generalize t / (2 * √2) = y
  have wc : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sq2
  have hI := Complex.I_sq
  push_cast
  generalize ((√2 : ℝ) : ℂ) = w at *
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, X, Y, Z, Matrix.one_apply, kroneckerMap_apply]
  grind

/-- **Non-vacuity.** The hypotheses hold with the maximal violation, and there the bound `s β + μ = 1` is attained. -/
theorem tight {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) (u v : QubitBasis) :
    IsState (Φ α) ∧ (bellOp α (obs0 (π / 4)) (obs1 (π / 4)) (obs0 (bStar α)) (obs1 (bStar α)) * Φ α).trace = (√(8 + 2 * α ^ 2) : ℝ) ∧
      s α * √(8 + 2 * α ^ 2) + μ α = 1 ∧ extractability (Φ α) (target α u v) = 1 :=
  ⟨Φ_state h0 h2, max_violation h0 h2, by unfold μ q; ring,
    extractability_max h0 h2 (Φ_state h0 h2) (obs_facts _).1 (obs_facts _).2 (obs_facts _).1 (obs_facts _).2 (max_violation h0 h2) u v⟩

end TCHSH
#print axioms TCHSH.conjecture1
#print axioms TCHSH.conjecture1_measurements
#print axioms TCHSH.tight
