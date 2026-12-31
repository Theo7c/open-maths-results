import SwitchQ.Konig
import SwitchQ.Strength

/-! # The switch graph and the time scales -/

open Finset Real

namespace SwitchQ

variable {n : ℕ}

/-- The pair `e` uses the port `v`. -/
def At (v : Fin n ⊕ Fin n) (e : E n) : Prop := v = .inl e.1 ∨ v = .inr e.2

instance (v : Fin n ⊕ Fin n) : DecidablePred (At (n := n) v) := fun _ => by unfold At; infer_instance

lemma deg_eq {M : Type} [AddCommMonoid M] (x : E n → M) (v : Fin n ⊕ Fin n) :
    deg x v = ∑ e with At v e, x e := by
  rcases v with i | j
  · simp only [deg, Sum.elim_inl]
    rw [← sum_fst]
    exact sum_congr (by ext e; simp [At, eq_comm]) fun _ _ => rfl
  · simp only [deg, Sum.elim_inr]
    rw [← sum_snd]
    exact sum_congr (by ext e; simp [At, eq_comm]) fun _ _ => rfl

lemma sum_deg {M : Type} [AddCommMonoid M] (x : E n → M) : ∑ v, deg x v = 2 • ∑ e, x e := by
  rw [Fintype.sum_sum_type, two_nsmul, Fintype.sum_prod_type]
  simp only [deg, Sum.elim_inl, Sum.elim_inr]
  exact congrArg _ sum_comm

lemma sum_deg_inl {M : Type} [AddCommMonoid M] (x : E n → M) :
    ∑ i, deg x (.inl i) = ∑ e, x e := by
  rw [Fintype.sum_prod_type]; rfl

lemma sum_deg_inr {M : Type} [AddCommMonoid M] (x : E n → M) :
    ∑ i, deg x (.inr i) = ∑ e, x e := by
  rw [Fintype.sum_prod_type, sum_comm]; rfl

lemma deg_mono {x y : E n → ℝ} (h : ∀ e, x e ≤ y e) (v) : deg x v ≤ deg y v := by
  rw [deg_eq, deg_eq]; exact sum_le_sum fun e _ => h e

lemma deg_mono_nat {x y : E n → ℕ} (h : ∀ e, x e ≤ y e) (v) : deg x v ≤ deg y v := by
  rw [deg_eq, deg_eq]; exact sum_le_sum fun e _ => h e

lemma deg_add {M : Type} [AddCommMonoid M] (x y : E n → M) (v) :
    deg (fun e => x e + y e) v = deg x v + deg y v := by
  simp only [deg_eq, sum_add_distrib]

lemma deg_mul (c : ℝ) (x : E n → ℝ) (v) : deg (fun e => c * x e) v = c * deg x v := by
  simp only [deg_eq, mul_sum]

lemma deg_cast (x : E n → ℕ) (v) : ((deg x v : ℕ) : ℝ) = deg (fun e => (x e : ℝ)) v := by
  simp only [deg_eq, Nat.cast_sum]

/-- The two ends of a pair. -/
abbrev lf (e : E n) : Fin n ⊕ Fin n := .inl e.1
abbrev rt (e : E n) : Fin n ⊕ Fin n := .inr e.2

/-- A doubly stochastic matrix and a load. -/
structure Par (n : ℕ) where
  P : E n → ℝ
  P0 : ∀ e, 0 ≤ P e
  P1 : ∀ v, deg P v = 1
  ρ : ℝ
  ρ_half : 1 / 2 ≤ ρ
  ρ_lt : ρ < 1
  hn : 0 < n

namespace Par
variable (q : Par n)

include q in
lemma n1 : (1 : ℝ) ≤ n := by
  have := q.hn; exact_mod_cast this

/-- Edge strengths. -/
noncomputable def k (e : E n) : ℝ := strength lf rt q.P e

lemma k_le (e : E n) : q.k e ≤ 1 := by
  obtain ⟨U, hU, hs⟩ := strength_spec (l := lf) (r := rt) (w := q.P) e (by simp)
  refine (hs {lf e} (singleton_subset_iff.2 hU.1) (singleton_nonempty _) fun h => ?_).trans ?_
  · have := hU.2; rw [← h] at this; simp at this
  · rw [← q.P1 (.inl e.1), deg_eq]
    refine sum_le_sum_of_subset_of_nonneg (fun e' he' => ?_) fun e _ _ => q.P0 e
    simp only [mem_filter, mem_univ, true_and] at he' ⊢
    have := he'.2
    simp only [Cr, mem_singleton, reduceCtorEq, iff_false, not_not] at this
    exact Or.inl this.symm

lemma P_le_k (e : E n) : q.P e ≤ q.k e := by
  refine le_strength (l := lf) (r := rt) (U := {lf e, rt e}) (by simp) (by simp [Ins]) ?_
  intro S hS hne hn
  have hcr : Cr lf rt S e := by
    intro h
    by_cases h1 : lf e ∈ S
    · refine hn (subset_antisymm hS ?_)
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact h1
      · rw [mem_singleton.1 hx]; exact h.1 h1
    · obtain ⟨x, hx⟩ := hne
      rcases mem_insert.1 (hS hx) with rfl | hx'
      · exact h1 hx
      · rw [mem_singleton.1 hx'] at hx; exact h1 (h.2 hx)
  exact single_le_sum (f := q.P) (fun e _ => q.P0 e) (by
    simp only [mem_filter, mem_univ, true_and]; exact ⟨by simp [Ins], hcr⟩)

lemma k0 (e : E n) : 0 ≤ q.k e := (q.P0 e).trans (q.P_le_k e)

/-- `P_e / √k_e`. -/
noncomputable def p (e : E n) : ℝ := q.P e / √(q.k e)

lemma p0 (e : E n) : 0 ≤ q.p e := div_nonneg (q.P0 e) (sqrt_nonneg _)

lemma P_eq (e : E n) : q.P e = q.p e * √(q.k e) := by
  unfold p
  rcases (q.k0 e).eq_or_lt with h | h
  · have := q.P_le_k e; rw [← h] at this
    rw [le_antisymm this (q.P0 e)]; simp
  · rw [div_mul_cancel₀]; exact (sqrt_pos.2 h).ne'

lemma P_le_p (e : E n) : q.P e ≤ q.p e := by
  rw [q.P_eq e]
  exact mul_le_of_le_one_right (q.p0 e) (sqrt_le_one.2 (q.k_le e))

/-- The weighted sum at a port. -/
noncomputable def s (v : Fin n ⊕ Fin n) : ℝ := deg q.p v

lemma s1 (v) : 1 ≤ q.s v := (q.P1 v).symm.le.trans (deg_mono q.P_le_p v)

lemma s_sq (v) : q.s v ^ 2 ≤ deg (fun e => q.P e / q.k e) v := by
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul ({e | At v e} : Finset (E n)) (r := q.p) (f := q.P)
    (g := fun e => q.P e / q.k e) (fun e _ => q.P0 e) (fun e _ => div_nonneg (q.P0 e) (q.k0 e))
    (fun e _ => by unfold p; rw [div_pow, sq_sqrt (q.k0 e)]; ring)
  rw [← deg_eq, ← deg_eq, ← deg_eq, q.P1, one_mul] at h
  exact h

lemma sum_Pk : ∑ e, q.P e / q.k e ≤ 2 * n := by
  have : Nonempty (Fin n) := ⟨⟨0, q.hn⟩⟩
  have h := sum_div_strength (l := lf) (r := rt) (w := q.P) (fun e => by simp) q.P0 _ univ rfl
    univ_nonempty
  have h2 : (#(univ : Finset (Fin n ⊕ Fin n)) : ℝ) = 2 * n := by simp; ring
  rw [h2] at h
  have h3 : ({e | Ins lf rt univ e} : Finset (E n)) = univ := by ext; simp [Ins]
  rw [h3] at h
  unfold k; linarith

lemma sum_s_sq : ∑ v, q.s v ^ 2 ≤ 4 * n := by
  have h := sum_deg fun e => q.P e / q.k e
  rw [nsmul_eq_mul] at h
  have := sum_le_sum fun v (_ : v ∈ univ) => q.s_sq v
  have := q.sum_Pk
  push_cast at h; linarith

lemma s_sq_le (v) : q.s v ^ 2 ≤ 2 * n := by
  refine (q.s_sq v).trans (le_trans ?_ q.sum_Pk)
  rw [deg_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => div_nonneg (q.P0 e) (q.k0 e)

lemma sum_p : ∑ e, q.p e ≤ 2 * n := by
  have h := sum_deg q.p
  rw [nsmul_eq_mul] at h
  have h1 : ∑ v, deg q.p v ≤ ∑ v, q.s v ^ 2 := sum_le_sum fun v _ => by
    have := q.s1 v; unfold s at this ⊢; nlinarith
  have := q.sum_s_sq
  push_cast at h; linarith

/-! ## Scales -/

noncomputable def ε : ℝ := 1 - q.ρ
lemma ε0 : 0 < q.ε := by have := q.ρ_lt; unfold ε; linarith
lemma ε1 : q.ε ≤ 1 / 2 := by have := q.ρ_half; unfold ε; linarith
lemma ρ0 : 0 < q.ρ := by have := q.ρ_half; linarith

/-- `2 + ln N`, with `N = 2n`. -/
noncomputable def L (_ : Par n) : ℝ := 2 + log (2 * n)
lemma L2 : 2 ≤ q.L := by
  have := log_nonneg (by have := q.n1; linarith : (1:ℝ) ≤ 2 * n); unfold L; linarith

def K (_ : Par n) : ℕ := Nat.clog 2 (8 * n)
lemma K_spec : 8 * n ≤ 2 ^ q.K := Nat.le_pow_clog (by norm_num) _
lemma K1 : 1 ≤ q.K := by
  by_contra h
  have h0 : q.K = 0 := by omega
  have := q.K_spec; rw [h0] at this; have := q.hn; omega
lemma K1' : (1 : ℝ) ≤ q.K := by exact_mod_cast q.K1

noncomputable def b0 : ℕ := ⌈2 * q.K / q.ε⌉₊
lemma b0_ge : 2 * q.K ≤ q.ε * q.b0 := by
  have := Nat.le_ceil (2 * q.K / q.ε)
  rw [div_le_iff₀ q.ε0] at this
  unfold b0; linarith
lemma b0_le : q.ε * q.b0 ≤ 3 * q.K := by
  have h := (Nat.ceil_lt_add_one (a := 2 * q.K / q.ε)
    (div_nonneg (by positivity) q.ε0.le)).le
  have h2 := mul_le_mul_of_nonneg_left h q.ε0.le
  rw [mul_add, mul_div_cancel₀ _ q.ε0.ne'] at h2
  have := q.K1'; have := q.ε1
  unfold b0; linarith
lemma b0_two : (2 : ℝ) ≤ q.b0 := by
  have := q.b0_ge; have := q.K1'; have := q.ε1; have := q.ε0
  have h : (0:ℝ) ≤ q.b0 := Nat.cast_nonneg _
  nlinarith

/-- Block lengths. -/
noncomputable def b (j : ℕ) : ℕ := 2 ^ j * q.b0
lemma b_zero : q.b 0 = q.b0 := by simp [b]
lemma b_succ (j : ℕ) : q.b (j + 1) = q.b j + q.b j := by unfold b; ring
lemma b_succ' (j : ℕ) : (q.b (j + 1) : ℝ) = 2 * q.b j := by rw [b_succ]; push_cast; ring
lemma b2 (j : ℕ) : (2 : ℝ) ≤ q.b j := by
  have h1 := q.b0_two
  have h2 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  unfold b; push_cast; nlinarith
lemma bpos (j : ℕ) : (0 : ℝ) < q.b j := by have := q.b2 j; linarith

lemma m_ex : ∃ m, 2 ^ 46 * q.K ^ 2 * q.L * (2 * n) ≤ q.ε ^ 2 * q.b m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 ^ 46 * q.K ^ 2 * q.L * (2 * n) / q.ε ^ 2)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨m, ?_⟩
  have h := q.ε0
  rw [div_lt_iff₀ (by positivity)] at hm
  refine hm.le.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := q.b0_two
  unfold b; push_cast
  exact le_mul_of_one_le_right (by positivity) (by linarith)

open Classical in
/-- The top level. -/
noncomputable def m : ℕ := Nat.find q.m_ex
lemma m_spec : 2 ^ 46 * q.K ^ 2 * q.L * (2 * n) ≤ q.ε ^ 2 * q.b q.m := Nat.find_spec q.m_ex
lemma m_min {j : ℕ} (h : j < q.m) : q.ε ^ 2 * q.b j < 2 ^ 46 * q.K ^ 2 * q.L * (2 * n) :=
  not_le.1 (Nat.find_min q.m_ex h)

noncomputable def H (j : ℕ) : ℝ := q.L + q.m - j
lemma H_succ (j : ℕ) : q.H j = q.H (j + 1) + 1 := by unfold H; push_cast; ring
lemma H_ge {j : ℕ} (h : j ≤ q.m) : q.L ≤ q.H j := by
  have : (j : ℝ) ≤ q.m := by exact_mod_cast h
  unfold H; linarith
lemma H2 {j : ℕ} (h : j ≤ q.m) : 2 ≤ q.H j := q.L2.trans (q.H_ge h)

noncomputable def ell (j : ℕ) : ℝ := √(q.b j * q.H j)
lemma ell0 (j : ℕ) : 0 ≤ q.ell j := sqrt_nonneg _
lemma ell_sq {j : ℕ} (h : j ≤ q.m) : q.ell j ^ 2 = q.b j * q.H j :=
  sq_sqrt (mul_nonneg (q.bpos j).le (by have := q.H2 h; linarith))
lemma ell_pos {j : ℕ} (h : j ≤ q.m) : 0 < q.ell j :=
  sqrt_pos.2 (mul_pos (q.bpos j) (by have := q.H2 h; linarith))

lemma ell_succ_le {j : ℕ} (h : j + 1 ≤ q.m) : q.ell (j + 1) ≤ 3 / 2 * q.ell j := by
  refine abs_le_of_sq_le_sq' ?_ (by have := q.ell0 j; positivity) |>.2
  rw [mul_pow, q.ell_sq h, q.ell_sq (by omega), b_succ', q.H_succ j]
  have := q.H2 h; have := q.bpos j
  nlinarith [mul_pos (q.bpos j) (by linarith : 0 < q.H (j+1))]

lemma ell_le_succ {j : ℕ} (h : j + 1 ≤ q.m) : q.ell j ≤ 7 / 8 * q.ell (j + 1) := by
  refine abs_le_of_sq_le_sq' ?_ (by have := q.ell0 (j+1); positivity) |>.2
  rw [mul_pow, q.ell_sq h, q.ell_sq (by omega), b_succ', q.H_succ j]
  have := q.H2 h; have := q.bpos j
  nlinarith [mul_nonneg (q.bpos j).le (by linarith : 0 ≤ q.H (j+1) - 2)]

lemma ell_mono {j : ℕ} (h : j + 1 ≤ q.m) : q.ell j ≤ q.ell (j + 1) := by
  have := q.ell_le_succ h; have := q.ell0 (j+1); linarith

lemma b_le_ell {j : ℕ} (h : j ≤ q.m) : 2 * (q.b j : ℝ) ≤ q.ell j ^ 2 := by
  rw [q.ell_sq h]; have := q.H2 h; nlinarith [q.bpos j]

/-- Sums of `ell` over the lower levels. -/
lemma sum_ell {j : ℕ} (h : j ≤ q.m) : ∑ i ∈ range j, q.ell i ≤ 7 * q.ell j := by
  induction j with
  | zero => have := q.ell0 0; simp; linarith
  | succ j ih =>
    rw [sum_range_succ]
    have := ih (by omega); have := q.ell_le_succ h; linarith

/-- Sums of `ell / b` over the higher levels. -/
lemma sum_ell_div {j M : ℕ} (hj : j ≤ M) (h : M ≤ q.m) :
    ∑ i ∈ Ioc j M, q.ell i / q.b i + 3 * (q.ell M / q.b M) ≤ 3 * (q.ell j / q.b j) := by
  induction M, hj using Nat.le_induction with
  | base => simp
  | succ M hjM ih =>
    have h1 := ih (by omega)
    have h2 : q.ell (M+1) / q.b (M+1) ≤ 3 / 4 * (q.ell M / q.b M) := by
      rw [b_succ', div_le_iff₀ (by have := q.bpos M; linarith)]
      have := q.ell_succ_le h
      have e : 3 / 4 * (q.ell M / q.b M) * (2 * q.b M) = 3 / 2 * q.ell M := by
        have := (q.bpos M).ne'; field_simp; ring
      rw [e]; exact this
    rw [← Finset.sum_Ioc_consecutive _ hjM (Nat.le_succ M)]
    rw [show Ioc M M.succ = {M+1} by ext; simp, sum_singleton]
    linarith

/-! ## Eligibility -/

/-- `e` is eligible at level `j`. -/
def Elig (j : ℕ) (e : E n) : Prop := 1 ≤ j ∧ 2 ^ 26 * q.H j / q.b j ≤ q.k e

lemma thr_anti {j : ℕ} (h : j + 1 ≤ q.m) :
    2 ^ 26 * q.H (j + 1) / q.b (j + 1) ≤ 2 ^ 26 * q.H j / q.b j := by
  rw [b_succ', q.H_succ j, div_le_div_iff₀ (by have := q.bpos j; linarith) (q.bpos j)]
  have := q.H2 h; nlinarith [q.bpos j, mul_pos (q.bpos j) (by linarith : 0 < q.H (j+1))]

lemma Elig.succ {j : ℕ} {e : E n} (h : q.Elig j e) (hj : j + 1 ≤ q.m) : q.Elig (j + 1) e :=
  ⟨by omega, (q.thr_anti hj).trans h.2⟩

/-- Eligible edges: the margin is a small part of the traffic. -/
lemma Elig.small {j : ℕ} {e : E n} (h : q.Elig j e) (hj : j ≤ q.m) :
    256 * q.ell j * q.p e ≤ q.b j * q.P e / 32 := by
  have h1 : 2 ^ 13 * q.ell j ≤ q.b j * √(q.k e) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (q.bpos j).le (sqrt_nonneg _)) |>.2
    rw [mul_pow, mul_pow, q.ell_sq hj, sq_sqrt (q.k0 e)]
    have h2 := h.2
    rw [div_le_iff₀ (q.bpos j)] at h2
    nlinarith [q.bpos j]
  rw [q.P_eq e]
  nlinarith [mul_le_mul_of_nonneg_right h1 (q.p0 e)]

/-- Edges below the threshold carry little traffic. -/
lemma low_small {j : ℕ} {e : E n} (h : q.k e < 2 ^ 26 * q.H j / q.b j) (hj : j ≤ q.m) :
    q.b j * q.P e ≤ 2 ^ 13 * q.ell j * q.p e := by
  have h1 : q.b j * √(q.k e) ≤ 2 ^ 13 * q.ell j := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by norm_num) (q.ell0 j)) |>.2
    rw [mul_pow, mul_pow, q.ell_sq hj, sq_sqrt (q.k0 e)]
    rw [lt_div_iff₀ (q.bpos j)] at h
    nlinarith [q.bpos j]
  rw [q.P_eq e]
  nlinarith [mul_le_mul_of_nonneg_right h1 (q.p0 e)]

/-! ## Finishing levels -/

def Fin' (v : Fin n ⊕ Fin n) (j : ℕ) : Prop :=
  2 ^ 23 * q.K * √(q.H j) * q.s v ≤ q.ε * √(q.b j)

noncomputable instance (v) : DecidablePred (q.Fin' v) := Classical.decPred _

lemma s0 (v) : 0 ≤ q.s v := by have := q.s1 v; linarith

lemma fin_iff (v) {j : ℕ} (hj : j ≤ q.m) :
    q.Fin' v j ↔ 2 ^ 46 * q.K ^ 2 * q.H j * q.s v ^ 2 ≤ q.ε ^ 2 * q.b j := by
  have h1 := q.H2 hj
  have h2 := q.s0 v
  have h3 := q.ε0
  unfold Fin'
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by linarith), sq_sqrt (q.bpos j).le]
  norm_num

lemma fin_m (v) : q.Fin' v q.m := by
  rw [q.fin_iff v le_rfl]
  refine le_trans ?_ q.m_spec
  have h : q.H q.m = q.L := by unfold H; ring
  rw [h]
  have := q.L2
  exact mul_le_mul_of_nonneg_left (q.s_sq_le v) (by positivity)

/-- The finishing level of a port. -/
noncomputable def jv (v : Fin n ⊕ Fin n) : ℕ := Nat.find ⟨_, q.fin_m v⟩
lemma jv_spec (v) : q.Fin' v (q.jv v) := Nat.find_spec (⟨_, q.fin_m v⟩ : ∃ j, q.Fin' v j)
lemma jv_min (v) {j : ℕ} (h : j < q.jv v) : ¬ q.Fin' v j :=
  Nat.find_min (⟨_, q.fin_m v⟩ : ∃ j, q.Fin' v j) h
lemma jv_le (v) : q.jv v ≤ q.m := Nat.find_min' (⟨_, q.fin_m v⟩ : ∃ j, q.Fin' v j) (q.fin_m v)

lemma jv_pos (v) : 1 ≤ q.jv v := by
  by_contra h
  have h0 : q.jv v = 0 := by omega
  have h1 := q.jv_spec v
  rw [h0, q.fin_iff v (Nat.zero_le _), b_zero] at h1
  have h2 := q.b0_le
  have h3 := q.K1'
  have h4 := q.H2 (Nat.zero_le q.m)
  have h5 := q.s1 v
  have h6 : 1 ≤ q.s v ^ 2 := one_le_pow₀ h5
  have h7 : q.ε ^ 2 * q.b0 ≤ 3 * q.K := by nlinarith [q.ε0, q.ε1]
  have h8 : (q.K : ℝ) ≤ q.K ^ 2 := by nlinarith
  have h9 : (q.K:ℝ) ^ 2 * 2 ≤ q.K ^ 2 * q.H 0 := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h10 : (q.K:ℝ) ^ 2 * q.H 0 ≤ q.K ^ 2 * q.H 0 * q.s v ^ 2 :=
    le_mul_of_one_le_right (by positivity) h6
  nlinarith

lemma m_lt (v) : q.m < q.jv v + q.K := by
  by_contra hcon
  have hK := q.K1
  have hm : 1 ≤ q.m := by omega
  have h1 := (q.fin_iff v (q.jv_le v)).1 (q.jv_spec v)
  have h2 := q.m_min (j := q.m - 1) (by omega)
  have h3 : (1:ℝ) ≤ q.s v ^ 2 := one_le_pow₀ (q.s1 v)
  have hL := q.L2
  have h4 : 2 ^ 46 * (q.K:ℝ) ^ 2 * q.L ≤ q.ε ^ 2 * q.b (q.jv v) := by
    refine le_trans ?_ h1
    have := q.H_ge (q.jv_le v)
    calc _ ≤ 2 ^ 46 * (q.K:ℝ) ^ 2 * q.H (q.jv v) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith)) h3
  have hn := q.n1
  have h5 : q.ε ^ 2 * q.b (q.m - 1) < q.ε ^ 2 * (q.b (q.jv v) * (2 * n)) := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ 2 * n)]
  have h6 := lt_of_mul_lt_mul_left h5 (sq_nonneg _)
  have h7 : q.b (q.m - 1) < q.b (q.jv v) * (2 * n) := by exact_mod_cast h6
  unfold b at h7
  have h8 : 2 ^ (q.m - 1) < 2 ^ q.jv v * (2 * n) := by
    by_contra h9
    push Not at h9
    have := Nat.mul_le_mul_right q.b0 h9
    nlinarith
  have h9 : 2 ^ q.jv v * (8 * n) ≤ 2 ^ (q.jv v + q.K) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ q.K_spec
  have h12 : 2 ^ q.jv v * (8 * n) = 4 * (2 ^ q.jv v * (2 * n)) := by ring
  have h10 : 2 ^ (q.jv v + q.K) ≤ 2 ^ q.m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h11 : 2 ^ q.m = 2 ^ (q.m - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  omega

/-- The logarithmic factor at the finishing levels. -/
noncomputable def Hb : ℝ := q.L + q.K

/-- (4): the packets waiting at levels up to the finishing level. -/
lemma sum_ell_s (v) : (∑ i ∈ range (q.jv v + 1), q.ell i) * q.s v ≤
    2 ^ 27 * q.K * q.Hb * q.s v ^ 2 / q.ε := by
  have hj := q.jv_pos v
  have hm := q.jv_le v
  obtain ⟨j, hj'⟩ : ∃ j, q.jv v = j + 1 := ⟨q.jv v - 1, by omega⟩
  have h1 := q.jv_min v (j := j) (by omega)
  unfold Fin' at h1
  push Not at h1
  have h2 : ∑ i ∈ range (q.jv v + 1), q.ell i ≤ 12 * q.ell j := by
    rw [sum_range_succ]
    have := q.sum_ell hm
    have := q.ell_succ_le (j := j) (by omega)
    rw [hj'] at *; linarith
  have hH2 := q.H2 (j := j) (by omega)
  have hHb : q.H j ≤ q.Hb := by
    have := q.m_lt v
    have h3 : (q.m : ℝ) ≤ j + q.K := by exact_mod_cast (by omega : q.m ≤ j + q.K)
    unfold H Hb; linarith
  have h3 : q.ε * q.ell j ≤ 2 ^ 23 * q.K * q.Hb * q.s v := by
    unfold ell
    rw [sqrt_mul (q.bpos j).le, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h1.le (sqrt_nonneg _)).trans ?_
    have h4 : √(q.H j) * √(q.H j) = q.H j := mul_self_sqrt (by linarith)
    have h5 : 2 ^ 23 * q.K * √(q.H j) * q.s v * √(q.H j) = 2 ^ 23 * q.K * q.s v * q.H j := by
      linear_combination (2 ^ 23 * q.K * q.s v) * h4
    rw [h5]
    have := mul_le_mul_of_nonneg_left hHb (mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ 23 * q.K) (q.s0 v))
    linarith
  rw [le_div_iff₀ q.ε0]
  have hs := q.s0 v
  calc _ ≤ 12 * q.ell j * q.s v * q.ε := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hs) q.ε0.le
    _ = 12 * (q.ε * q.ell j) * q.s v := by ring
    _ ≤ 12 * (2 ^ 23 * q.K * q.Hb * q.s v) * q.s v := by gcongr
    _ ≤ _ := by
      have : 0 ≤ q.K * q.Hb * q.s v ^ 2 := by
        have := q.L2; unfold Hb; positivity
      nlinarith

lemma Hb_ge (v) {j : ℕ} (hj : q.jv v ≤ j) : q.H j ≤ q.Hb := by
  have := q.m_lt v
  have h3 : (q.m : ℝ) ≤ j + q.K := by exact_mod_cast (by omega : q.m ≤ j + q.K)
  unfold H Hb; linarith

end Par
end SwitchQ
