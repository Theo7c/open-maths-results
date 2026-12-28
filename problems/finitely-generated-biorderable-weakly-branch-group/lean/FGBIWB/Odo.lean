import BIWB7.Interfaces

/-! # The odometer: one automorphism that is transitive on every level -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- Number of vertices of level `r`. -/
def N (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => N d r * d r

theorem N_pos (hd : ∀ n, 2 ≤ d n) (r : ℕ) : 0 < N d r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih => exact Nat.mul_pos ih (lt_of_lt_of_le two_pos (hd r))

theorem lt_N (hd : ∀ n, 2 ≤ d n) (r : ℕ) : r < N d r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih =>
    have h1 : N d r * 2 ≤ N d r * d r := Nat.mul_le_mul_left _ (hd r)
    change r + 1 < N d r * d r
    omega

/-- The number of the vertex of level `r` on the ray `x`. -/
def V : ℕ → X d → ℕ
  | 0, _ => 0
  | r + 1, x => V r x + N d r * (x r).val

theorem V_lt (r : ℕ) (x : X d) : V r x < N d r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih =>
    have h1 : N d r * ((x r).val + 1) ≤ N d r * d r := Nat.mul_le_mul_left _ (x r).2
    change V r x + N d r * (x r).val < N d r * d r
    rw [Nat.mul_add] at h1
    omega

theorem V_congr {r : ℕ} {x y : X d} (h : Pref r x y) : V r x = V r y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change V r x + _ = V r y + _
    rw [ih (h.mono r.le_succ), h r r.lt_succ_self]

theorem V_inj {r : ℕ} {x y : X d} (h : V r x = V r y) : Pref r x y := by
  induction r with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ r ih =>
    change V r x + N d r * (x r).val = V r y + N d r * (y r).val at h
    have hx := V_lt r x
    have hy := V_lt r y
    have h1 : V r x = V r y := by
      have := congrArg (· % N d r) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    have h2 : (x r).val = (y r).val := by
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact ih h1 i h3
    · exact Fin.ext h2

theorem V_modEq {r : ℕ} {x y : X d} : V r x ≡ V r y [MOD N d r] ↔ Pref r x y :=
  ⟨fun h => V_inj (by
    have := h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (V_lt r x), Nat.mod_eq_of_lt (V_lt r y)] at this),
   fun h => by rw [V_congr h]⟩

/-- Carry of `x + 1` into position `i`. -/
def cy (x : X d) : ℕ → ℕ
  | 0 => 1
  | i + 1 => ((x i).val + cy x i) / d i

/-- Borrow of `x - 1` out of position `i`. -/
def bw (x : X d) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if (x i).val < bw x i then 1 else 0

theorem bw_le (x : X d) (i : ℕ) : bw x i ≤ 1 := by
  cases i with
  | zero => exact le_rfl
  | succ i => change (if _ then 1 else 0) ≤ 1; split <;> omega

def suc (hd : ∀ n, 2 ≤ d n) (x : X d) : X d := fun i =>
  ⟨((x i).val + cy x i) % d i, Nat.mod_lt _ (lt_of_lt_of_le two_pos (hd i))⟩

def prd (x : X d) : X d := fun i =>
  ⟨(x i).val + d i * bw x (i + 1) - bw x i, by
    have h1 := (x i).2
    have h2 := bw_le x i
    change _ + d i * (if (x i).val < bw x i then 1 else 0) - _ < _
    split <;> omega⟩

theorem V_suc (hd : ∀ n, 2 ≤ d n) (r : ℕ) (x : X d) :
    V r (suc hd x) + N d r * cy x r = V r x + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : ((x r).val + cy x r) % d r + d r * (((x r).val + cy x r) / d r) =
      (x r).val + cy x r := Nat.mod_add_div _ _
    change V r (suc hd x) + N d r * (((x r).val + cy x r) % d r) +
      N d r * d r * (((x r).val + cy x r) / d r) = V r x + N d r * (x r).val + 1
    have h2 := congrArg (N d r * ·) h1
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h2
    omega

theorem V_prd (r : ℕ) (x : X d) : V r (prd x) + 1 = V r x + N d r * bw x r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : ((x r).val + d r * bw x (r + 1) - bw x r) + bw x r =
        (x r).val + d r * bw x (r + 1) := by
      have h1 := (x r).2
      have h2 := bw_le x r
      change _ + d r * (if (x r).val < bw x r then 1 else 0) - _ + _ =
        _ + d r * (if (x r).val < bw x r then 1 else 0)
      split <;> omega
    change V r (prd x) + N d r * ((x r).val + d r * bw x (r + 1) - bw x r) + 1 =
      V r x + N d r * (x r).val + N d r * d r * bw x (r + 1)
    have h2 := congrArg (N d r * ·) h1
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h2
    omega

theorem V_suc_mod (hd : ∀ n, 2 ≤ d n) (r : ℕ) (x : X d) :
    V r (suc hd x) ≡ V r x + 1 [MOD N d r] := by
  rw [← V_suc hd r x]
  simp [Nat.ModEq]

theorem V_prd_mod (r : ℕ) (x : X d) : V r (prd x) + 1 ≡ V r x [MOD N d r] := by
  rw [V_prd]
  simp [Nat.ModEq]

/-- The odometer. -/
def odo (hd : ∀ n, 2 ≤ d n) : A d :=
  ⟨⟨suc hd, prd, fun x => Pref.eq fun r => V_modEq.1 (Nat.ModEq.add_right_cancel' 1
        ((V_prd_mod r _).trans (V_suc_mod hd r x))),
      fun x => Pref.eq fun r => V_modEq.1 ((V_suc_mod hd r _).trans (V_prd_mod r x))⟩, by
    intro r x y
    change Pref r (suc hd x) (suc hd y) ↔ _
    rw [← V_modEq, ← V_modEq]
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel' 1
        ((V_suc_mod hd r x).symm.trans (h.trans (V_suc_mod hd r y)))
    · intro h
      exact (V_suc_mod hd r x).trans ((h.add_right 1).trans (V_suc_mod hd r y).symm)⟩

theorem V_pow (hd : ∀ n, 2 ≤ d n) (r j : ℕ) (x : X d) :
    V r ((odo hd ^ j) x) ≡ V r x + j [MOD N d r] := by
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih =>
    rw [pow_succ', mul_app]
    exact (V_suc_mod hd r _).trans (ih.add_right 1)

/-- Transitivity on every level. -/
theorem odo_trans (hd : ∀ n, 2 ≤ d n) (r : ℕ) (x y : X d) : ∃ j : ℕ, Pref r y ((odo hd ^ j) x) := by
  refine ⟨N d r - V r x + V r y, V_modEq.1 (Nat.ModEq.symm ((V_pow hd r _ x).trans ?_))⟩
  have h := V_lt r x
  have : V r x + (N d r - V r x + V r y) = V r y + N d r := by omega
  rw [this]
  simp [Nat.ModEq]

/-- A non-zero power fixes no ray. -/
theorem odo_free (hd : ∀ n, 2 ≤ d n) (j : ℕ) (x : X d) (h : (odo hd ^ j) x = x) : j = 0 := by
  have h1 := V_pow hd j j x
  rw [h] at h1
  have h2 : 0 ≡ j [MOD N d j] := Nat.ModEq.add_left_cancel' (V j x) h1
  exact Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_zero_iff_dvd).1 h2.symm) (lt_N hd j)

/-- `t ^ N_k` keeps the first `k` digits and adds `1` to digit `k`. -/
theorem odo_shift (hd : ∀ n, 2 ≤ d n) (k : ℕ) (x : X d) :
    Pref k ((odo hd ^ N d k) x) x ∧
      (((odo hd ^ N d k) x) k).val = ((x k).val + 1) % d k := by
  have h1 : Pref k ((odo hd ^ N d k) x) x :=
    V_modEq.1 ((V_pow hd k _ x).trans (by simp [Nat.ModEq]))
  refine ⟨h1, ?_⟩
  have h2 := V_pow hd (k + 1) (N d k) x
  change V k _ + N d k * _ ≡ V k x + N d k * _ + N d k [MOD N d k * d k] at h2
  rw [V_congr h1, Nat.add_assoc, ← Nat.mul_succ] at h2
  have h3 := Nat.ModEq.mul_left_cancel' (N_pos hd k).ne' (Nat.ModEq.add_left_cancel' _ h2)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (Fin.is_lt _)] at h3

end FGBIWB
