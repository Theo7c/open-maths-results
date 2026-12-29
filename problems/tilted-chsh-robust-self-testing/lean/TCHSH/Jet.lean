import TCHSH.Core
import TCHSH.EvalJ
import TCHSH.Pos
/-! Correctness of the second mode of the checker. -/
open Finset
noncomputable section
namespace TCHSH
open Eval

/-- one step of a program whose real constants are fixed -/
inductive SemC (env : List ℝ) : Op × ℝ → ℝ → Prop
  | add {i j X Y r} : env[i]? = some X → env[j]? = some Y → SemC env (.add i j, r) (X + Y)
  | sub {i j X Y r} : env[i]? = some X → env[j]? = some Y → SemC env (.sub i j, r) (X - Y)
  | mul {i j X Y r} : env[i]? = some X → env[j]? = some Y → SemC env (.mul i j, r) (X * Y)
  | scale {i n X} {m d : ℕ} {r : ℝ} : |r * 2 ^ 60 - m| ≤ (d : ℝ) → env[i]? = some X → SemC env (.scale i n m d, r) (X * sg n r)
  | addc {i n X} {m d : ℕ} {r : ℝ} : |r * 2 ^ 60 - m| ≤ (d : ℝ) → env[i]? = some X → SemC env (.addc i n m d, r) (X + sg n r)
  | sin {i X r} : env[i]? = some X → SemC env (.sin i, r) (Real.sin X)
  | cos {i X r} : env[i]? = some X → SemC env (.cos i, r) (Real.cos X)
  | sinc {i X r} : env[i]? = some X → SemC env (.sinc i, r) (Real.sinc X)
  | inv {i X r} : env[i]? = some X → SemC env (.inv i, r) X⁻¹
  | sqrt {i h X r} : env[i]? = some X → SemC env (.sqrt i h, r) (√X)
  | asin {i h X r} : env[i]? = some X → SemC env (.asin i h, r) (Real.arcsin X)
inductive RunC : List ℝ → List (Op × ℝ) → ℝ → Prop
  | nil {X env} : RunC (X :: env) [] X
  | cons {env o l X Y} : SemC env o X → RunC (X :: env) l Y → RunC env (o :: l) Y

/-- value and first-order part -/
structure L3 where
  v : ℝ
  p : ℝ
  q : ℝ
def getL : List L3 → ℕ → L3
  | [], _ => ⟨0, 0, 0⟩
  | x :: _, 0 => x
  | _ :: l, n + 1 => getL l n
def stepL (env : List L3) : Op × ℝ → L3
  | (.add i j, _) => ⟨(getL env i).v + (getL env j).v, (getL env i).p + (getL env j).p, (getL env i).q + (getL env j).q⟩
  | (.sub i j, _) => ⟨(getL env i).v + (getL env j).v * sg true 1, (getL env i).p + (getL env j).p * sg true 1, (getL env i).q + (getL env j).q * sg true 1⟩
  | (.mul i j, _) => ⟨(getL env i).v * (getL env j).v, (getL env i).v * (getL env j).p + (getL env i).p * (getL env j).v,
      (getL env i).v * (getL env j).q + (getL env i).q * (getL env j).v⟩
  | (.scale i n _ _, r) => ⟨(getL env i).v * sg n r, (getL env i).p * sg n r, (getL env i).q * sg n r⟩
  | (.addc i n _ _, r) => ⟨(getL env i).v + sg n r, (getL env i).p, (getL env i).q⟩
  | (.sin i, _) => ⟨Real.sin (getL env i).v, Real.cos (getL env i).v * (getL env i).p, Real.cos (getL env i).v * (getL env i).q⟩
  | (.cos i, _) => ⟨Real.cos (getL env i).v, Real.sin (getL env i).v * (getL env i).p, Real.sin (getL env i).v * (getL env i).q⟩
  | (.sinc i, _) => ⟨Real.sinc (getL env i).v, 0, 0⟩
  | (.inv i, _) => ⟨(getL env i).v⁻¹, -((getL env i).v⁻¹ * (getL env i).v⁻¹) * (getL env i).p, -((getL env i).v⁻¹ * (getL env i).v⁻¹) * (getL env i).q⟩
  | (.sqrt i _, _) => ⟨√(getL env i).v, (√(getL env i).v + √(getL env i).v)⁻¹ * (getL env i).p, (√(getL env i).v + √(getL env i).v)⁻¹ * (getL env i).q⟩
  | (.asin i _, _) => ⟨Real.arcsin (getL env i).v, 0, 0⟩
def runL : List (Op × ℝ) → List L3 → L3
  | [], env => getL env 0
  | o :: l, env => runL l (stepL env o :: env)

def s3R (x : ℝ) : ℝ := if x = 0 then -(1 / 6) else (Real.sinc x - 1) / x ^ 2
theorem s3R_eq (x : ℝ) : Real.sinc x = 1 + s3R x * x ^ 2 := by
  unfold s3R; split_ifs with h
  · simp [h]
  · field_simp; ring
theorem s3_tail {x : ℝ} (hx : |x| ≤ 8 / 5) :
    |s3R x - ∑ k ∈ range 12, (-1) ^ (k + 1) * x ^ (2 * k) / (2 * k + 3).factorial| ≤ 1 / 2 ^ 61 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [s3R, sum_range_succ, Nat.factorial]; norm_num
  have hp : 0 < |x| := abs_pos.mpr h0
  have h := (trig_tail (x := x) (n := 13) (by norm_num at hx ⊢; linarith)).2
  have e : Real.sin x - ∑ k ∈ range 13, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial
      = x ^ 3 * (s3R x - ∑ k ∈ range 12, (-1) ^ (k + 1) * x ^ (2 * k) / (2 * k + 3).factorial) := by
    have e1 : Real.sin x = x * Real.sinc x := by rw [Real.sinc_of_ne_zero h0, mul_div_cancel₀ _ h0]
    rw [e1, s3R_eq, sum_range_succ', mul_sub, mul_sum]
    have e2 : ∀ k ∈ range 12, x ^ 3 * ((-1) ^ (k + 1) * x ^ (2 * k) / (2 * k + 3).factorial) = (-1) ^ (k + 1) * x ^ (2 * (k + 1) + 1) / (2 * (k + 1) + 1).factorial :=
      fun k _ => by rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, pow_add]; ring
    rw [sum_congr rfl e2]; simp; ring
  rw [e, abs_mul, abs_pow] at h
  have h2 : |x| ^ 23 ≤ (8 / 5) ^ 23 := by gcongr
  have h3 : |x| ^ (2 * 13) / (2 * 13).factorial * 2 = |x| ^ 3 * (|x| ^ 23 / (2 * 13).factorial * 2) := by ring
  rw [h3] at h
  refine (le_of_mul_le_mul_left h (by positivity)).trans ?_
  have h4 : ((2 * 13).factorial : ℝ) = 403291461126605635584000000 := by norm_num [Nat.factorial]
  rw [h4]
  calc _ ≤ (8 / 5 : ℝ) ^ 23 / 403291461126605635584000000 * 2 := by gcongr
    _ ≤ _ := by norm_num

section
variable {K L : Finset ℕ} {c : Cst} {z : ℕ → ℝ} (hc : CstFor K L c) (g0 : Geo K L z)
include hc g0
theorem s3_ok {k : TM → Bool} {t : TM} {X : ℝ} (ht : Good K z t X) (h : Eval.s3 c t k = true) : ∃ r, Good K z r (s3R X) ∧ k r = true := by
  unfold Eval.s3 at h
  obtain ⟨hX, h⟩ := small_ok g0 ht h
  obtain ⟨u, hu, h⟩ := mul_ok hc g0 ht ht h
  obtain ⟨r, hr, -, h⟩ := con_ok hc g0 h
  have hT := s3_tail hX
  obtain ⟨T, eT⟩ : ∃ T, T = s3R X - ∑ k ∈ range 12, (-1) ^ (k + 1) * X ^ (2 * k) / (2 * k + 3).factorial := ⟨_, rfl⟩
  rw [← eT] at hT
  obtain ⟨r', hr', h⟩ := series_ok hc g0 hu s3Co [(false, 1 / 15511210043330985984000000), (true, 1 / 25852016738884976640000), (false, 1 / 51090942171709440000), (true, 1 / 121645100408832000), (false, 1 / 355687428096000), (true, 1 / 1307674368000), (false, 1 / 6227020800), (true, 1 / 39916800), (false, 1 / 362880), (true, 1 / 5040), (false, 1 / 120), (true, 1 / 6 - T)] (by
      unfold s3Co
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, ?_⟩ .nil
      rw [abs_le] at *; push_cast; constructor <;> norm_num at * <;> linarith [hT.1, hT.2]) r _ hr h
  refine ⟨r', ?_, h⟩
  convert hr' using 1
  rw [eT]; simp only [horn, sg, sum_range_succ, range_zero, sum_empty]; norm_num [Nat.factorial]; ring

def GO (K : Finset ℕ) (z : ℕ → ℝ) (o : OT) (X : ℝ) : Prop := match o with | none => X = 0 | some t => Good K z t X
variable {k : OT → Bool} {a b : OT} {X Y : ℝ}
theorem addO_ok (ha : GO K z a X) (hb : GO K z b Y) (h : addO c a b k = true) : ∃ r, GO K z r (X + Y) ∧ k r = true := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [addO, GO] at *
  · exact ⟨none, by simp [ha, hb], h⟩
  · exact ⟨some b, by simpa [ha] using hb, h⟩
  · exact ⟨some a, by simpa [hb] using ha, h⟩
  · obtain ⟨r, hr, h⟩ := add_ok hc ha hb h; exact ⟨some r, hr, h⟩
theorem mulO_ok (ha : GO K z a X) (hb : GO K z b Y) (h : mulO c a b k = true) : ∃ r, GO K z r (X * Y) ∧ k r = true := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [mulO, GO] at *
  · exact ⟨none, by simp [ha], h⟩
  · exact ⟨none, by simp [ha], h⟩
  · exact ⟨none, by simp [hb], h⟩
  · obtain ⟨r, hr, h⟩ := mul_ok hc g0 ha hb h; exact ⟨some r, hr, h⟩
theorem scaleO_ok {r : ℝ} {n : Bool} {m d : ℕ} (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (ha : GO K z a X) (h : scaleO c a n m d k = true) :
    ∃ t, GO K z t (X * sg n r) ∧ k t = true := by
  rcases a with _ | a <;> simp only [scaleO, GO] at *
  · exact ⟨none, by simp [ha], h⟩
  · obtain ⟨r, hr, h⟩ := scale_ok hc g0 hr ha h; exact ⟨some r, hr, h⟩

/-- `j` describes the number `X = l.v + d*A + u*B` -/
structure GJ (K : Finset ℕ) (z : ℕ → ℝ) (d u : ℝ) (j : JM) (l : L3) (X x11 x12 x22 A B : ℝ) : Prop where
  h0 : GO K z j.x0 l.v
  h1 : GO K z j.x1 l.p
  h2 : GO K z j.x2 l.q
  h11 : GO K z j.x11 x11
  h12 : GO K z j.x12 x12
  h22 : GO K z j.x22 x22
  hA : GO K z j.A A
  hB : GO K z j.B B
  eA : A = l.p + d * x11 + u * x12
  eB : B = l.q + u * x22
  eX : X = l.v + d * A + u * B
def GJE (K : Finset ℕ) (z : ℕ → ℝ) (d u : ℝ) (j : JM) (l : L3) (X : ℝ) : Prop := ∃ x11 x12 x22 A B, GJ K z d u j l X x11 x12 x22 A B

variable {vd vu : TM} {d u : ℝ} (hd : Good K z vd d) (hu : Good K z vu u) {kj : JM → Bool}
include hd hu
theorem mkJ_ok {x0 x1 x2 x11 x12 x22 : OT} {v p q y11 y12 y22 X : ℝ} (h0 : GO K z x0 v) (h1 : GO K z x1 p) (h2 : GO K z x2 q)
    (h11 : GO K z x11 y11) (h12 : GO K z x12 y12) (h22 : GO K z x22 y22) (eX : X = v + d * (p + d * y11 + u * y12) + u * (q + u * y22))
    (h : mkJ c vd vu x0 x1 x2 x11 x12 x22 kj = true) : ∃ j, GJE K z d u j ⟨v, p, q⟩ X ∧ kj j = true := by
  unfold mkJ at h
  obtain ⟨_, a1, h⟩ := mulO_ok hc g0 (a := some vd) hd h11 h
  obtain ⟨_, a2, h⟩ := mulO_ok hc g0 (a := some vu) hu h12 h
  obtain ⟨_, a3, h⟩ := addO_ok hc g0 h1 a1 h
  obtain ⟨_, a4, h⟩ := addO_ok hc g0 a3 a2 h
  obtain ⟨_, a5, h⟩ := mulO_ok hc g0 (a := some vu) hu h22 h
  obtain ⟨_, a6, h⟩ := addO_ok hc g0 h2 a5 h
  exact ⟨_, ⟨_, _, _, _, _, h0, h1, h2, h11, h12, h22, a4, a6, rfl, rfl, eX⟩, h⟩

variable {x y : JM} {l l' : L3}
omit hd hu in
theorem addJ_ok (hx : GJE K z d u x l X) (hy : GJE K z d u y l' Y) (h : addJ c x y kj = true) :
    ∃ j, GJE K z d u j ⟨l.v + l'.v, l.p + l'.p, l.q + l'.q⟩ (X + Y) ∧ kj j = true := by
  obtain ⟨_, _, _, _, _, x⟩ := hx; obtain ⟨_, _, _, _, _, y⟩ := hy
  unfold addJ at h
  obtain ⟨_, a0, h⟩ := addO_ok hc g0 x.h0 y.h0 h; obtain ⟨_, a1, h⟩ := addO_ok hc g0 x.h1 y.h1 h
  obtain ⟨_, a2, h⟩ := addO_ok hc g0 x.h2 y.h2 h; obtain ⟨_, a3, h⟩ := addO_ok hc g0 x.h11 y.h11 h
  obtain ⟨_, a4, h⟩ := addO_ok hc g0 x.h12 y.h12 h; obtain ⟨_, a5, h⟩ := addO_ok hc g0 x.h22 y.h22 h
  obtain ⟨_, a6, h⟩ := addO_ok hc g0 x.hA y.hA h; obtain ⟨_, a7, h⟩ := addO_ok hc g0 x.hB y.hB h
  refine ⟨_, ⟨_, _, _, _, _, a0, a1, a2, a3, a4, a5, a6, a7, ?_, ?_, ?_⟩, h⟩ <;> dsimp only
  · rw [x.eA, y.eA]; ring
  · rw [x.eB, y.eB]; ring
  · rw [x.eX, y.eX]; ring
omit hd hu in
theorem scaleJ_ok {r : ℝ} {n : Bool} {m e : ℕ} (hr : |r * 2 ^ 60 - m| ≤ (e : ℝ)) (hx : GJE K z d u x l X) (h : scaleJ c x n m e kj = true) :
    ∃ j, GJE K z d u j ⟨l.v * sg n r, l.p * sg n r, l.q * sg n r⟩ (X * sg n r) ∧ kj j = true := by
  obtain ⟨_, _, _, _, _, x⟩ := hx
  unfold scaleJ at h
  obtain ⟨_, a0, h⟩ := scaleO_ok hc g0 hr x.h0 h; obtain ⟨_, a1, h⟩ := scaleO_ok hc g0 hr x.h1 h
  obtain ⟨_, a2, h⟩ := scaleO_ok hc g0 hr x.h2 h; obtain ⟨_, a3, h⟩ := scaleO_ok hc g0 hr x.h11 h
  obtain ⟨_, a4, h⟩ := scaleO_ok hc g0 hr x.h12 h; obtain ⟨_, a5, h⟩ := scaleO_ok hc g0 hr x.h22 h
  obtain ⟨_, a6, h⟩ := scaleO_ok hc g0 hr x.hA h; obtain ⟨_, a7, h⟩ := scaleO_ok hc g0 hr x.hB h
  refine ⟨_, ⟨_, _, _, _, _, a0, a1, a2, a3, a4, a5, a6, a7, ?_, ?_, ?_⟩, h⟩ <;> dsimp only
  · rw [x.eA]; ring
  · rw [x.eB]; ring
  · rw [x.eX]; ring
omit hd hu in
theorem addcJ_ok {r : ℝ} {n : Bool} {m e : ℕ} (hr : |r * 2 ^ 60 - m| ≤ (e : ℝ)) (hx : GJE K z d u x l X) (h : addcJ c x n m e kj = true) :
    ∃ j, GJE K z d u j ⟨l.v + sg n r, l.p, l.q⟩ (X + sg n r) ∧ kj j = true := by
  obtain ⟨_, _, _, _, _, x⟩ := hx
  have h0 := x.h0
  unfold addcJ at h
  split at h
  · rename_i e0; rw [e0] at h0
    obtain ⟨_, a0, -, h⟩ := con_ok hc g0 h
    obtain ⟨_, a1, h⟩ := addc_ok hc g0 hr a0 h
    have h0 : l.v = 0 := h0
    refine ⟨_, ?_, h⟩
    refine ⟨_, _, _, _, _, ?_, x.h1, x.h2, x.h11, x.h12, x.h22, x.hA, x.hB, x.eA, x.eB, ?_⟩
    · show Good K z _ _; convert a1 using 1; simp [h0]
    · dsimp only; rw [x.eX]; ring
  · rename_i t e0; rw [e0] at h0
    obtain ⟨_, a1, h⟩ := addc_ok hc g0 hr h0 h
    refine ⟨_, ?_, h⟩
    refine ⟨_, _, _, _, _, a1, x.h1, x.h2, x.h11, x.h12, x.h22, x.hA, x.hB, x.eA, x.eB, ?_⟩
    dsimp only; rw [x.eX]; ring
theorem mulJ_ok (hx : GJE K z d u x l X) (hy : GJE K z d u y l' Y) (h : mulJ c vd vu x y kj = true) :
    ∃ j, GJE K z d u j ⟨l.v * l'.v, l.v * l'.p + l.p * l'.v, l.v * l'.q + l.q * l'.v⟩ (X * Y) ∧ kj j = true := by
  obtain ⟨_, _, _, _, _, x⟩ := hx; obtain ⟨_, _, _, _, _, y⟩ := hy
  unfold mulJ at h
  obtain ⟨_, a0, h⟩ := mulO_ok hc g0 x.h0 y.h0 h
  obtain ⟨_, b1, h⟩ := mulO_ok hc g0 x.h0 y.h1 h; obtain ⟨_, b2, h⟩ := mulO_ok hc g0 x.h1 y.h0 h; obtain ⟨_, a1, h⟩ := addO_ok hc g0 b1 b2 h
  obtain ⟨_, b1, h⟩ := mulO_ok hc g0 x.h0 y.h2 h; obtain ⟨_, b2, h⟩ := mulO_ok hc g0 x.h2 y.h0 h; obtain ⟨_, a2, h⟩ := addO_ok hc g0 b1 b2 h
  obtain ⟨_, b1, h⟩ := mulO_ok hc g0 x.h0 y.h11 h; obtain ⟨_, b2, h⟩ := mulO_ok hc g0 x.h11 y.h0 h; obtain ⟨_, b3, h⟩ := mulO_ok hc g0 x.hA y.hA h
  obtain ⟨_, b4, h⟩ := addO_ok hc g0 b1 b2 h; obtain ⟨_, a3, h⟩ := addO_ok hc g0 b4 b3 h
  obtain ⟨_, b1, h⟩ := mulO_ok hc g0 x.h0 y.h12 h; obtain ⟨_, b2, h⟩ := mulO_ok hc g0 x.h12 y.h0 h; obtain ⟨_, b3, h⟩ := mulO_ok hc g0 x.hA y.hB h
  obtain ⟨_, b5, h⟩ := mulO_ok hc g0 x.hB y.hA h
  obtain ⟨_, b4, h⟩ := addO_ok hc g0 b1 b2 h; obtain ⟨_, b6, h⟩ := addO_ok hc g0 b4 b3 h; obtain ⟨_, a4, h⟩ := addO_ok hc g0 b6 b5 h
  obtain ⟨_, b1, h⟩ := mulO_ok hc g0 x.h0 y.h22 h; obtain ⟨_, b2, h⟩ := mulO_ok hc g0 x.h22 y.h0 h; obtain ⟨_, b3, h⟩ := mulO_ok hc g0 x.hB y.hB h
  obtain ⟨_, b4, h⟩ := addO_ok hc g0 b1 b2 h; obtain ⟨_, a5, h⟩ := addO_ok hc g0 b4 b3 h
  refine mkJ_ok hc g0 hd hu a0 a1 a2 a3 a4 a5 ?_ h
  have e1 := x.eA; have e2 := x.eB; have e3 := y.eA; have e4 := y.eB
  rw [x.eX, y.eX]
  linear_combination (d * l'.v) * e1 + (u * l'.v) * e2 + (d * l.v) * e3 + (u * l.v) * e4
/-- a function with an exact second-order expansion -/
theorem appJ_ok {f0 f1 R : OT} {F0 F1 r : ℝ} (hx : GJE K z d u x l X) (a0 : GO K z f0 F0) (a1 : GO K z f1 F1) (a2 : GO K z R r)
    (eY : Y = F0 + F1 * (X - l.v) + r * (X - l.v) ^ 2) (h : appJ c vd vu x f0 f1 R kj = true) :
    ∃ j, GJE K z d u j ⟨F0, F1 * l.p, F1 * l.q⟩ Y ∧ kj j = true := by
  obtain ⟨_, _, _, _, _, x⟩ := hx
  unfold appJ at h
  obtain ⟨_, z1, h⟩ := mulO_ok hc g0 a1 x.h1 h; obtain ⟨_, z2, h⟩ := mulO_ok hc g0 a1 x.h2 h
  obtain ⟨_, ra, h⟩ := mulO_ok hc g0 a2 x.hA h; obtain ⟨_, aa, h⟩ := mulO_ok hc g0 ra x.hA h; obtain ⟨_, ab, h⟩ := mulO_ok hc g0 ra x.hB h
  obtain ⟨_, ab2, h⟩ := addO_ok hc g0 ab ab h; obtain ⟨_, rb, h⟩ := mulO_ok hc g0 a2 x.hB h; obtain ⟨_, bb, h⟩ := mulO_ok hc g0 rb x.hB h
  obtain ⟨_, p, h⟩ := mulO_ok hc g0 a1 x.h11 h; obtain ⟨_, z11, h⟩ := addO_ok hc g0 p aa h
  obtain ⟨_, p, h⟩ := mulO_ok hc g0 a1 x.h12 h; obtain ⟨_, z12, h⟩ := addO_ok hc g0 p ab2 h
  obtain ⟨_, p, h⟩ := mulO_ok hc g0 a1 x.h22 h; obtain ⟨_, z22, h⟩ := addO_ok hc g0 p bb h
  refine mkJ_ok hc g0 hd hu a0 z1 z2 z11 z12 z22 ?_ h
  have e1 := x.eA; have e2 := x.eB
  rw [eY, x.eX]
  linear_combination (F1 * d) * e1 + (F1 * u) * e2
theorem hJ_ok {k : TM → Bool} (hx : GJE K z d u x l X) (h : hJ c vd vu x k = true) : ∃ t, Good K z t (X - l.v) ∧ k t = true := by
  obtain ⟨_, _, _, _, _, x⟩ := hx
  unfold hJ at h
  obtain ⟨_, a1, h⟩ := mulO_ok hc g0 (a := some vd) hd x.hA h
  obtain ⟨_, a2, h⟩ := mulO_ok hc g0 (a := some vu) hu x.hB h
  obtain ⟨r, a3, h⟩ := addO_ok hc g0 a1 a2 h
  rcases r with _ | r
  · simp at h
  · refine ⟨r, ?_, h⟩; have e := x.eX; convert (show Good K z r _ from a3) using 1; linarith
omit hc g0 hd hu in
theorem isP_ok (hx : GJE K z d u x l X) (h : isP x = true) : l.p = 0 ∧ l.q = 0 ∧ X = l.v := by
  obtain ⟨_, _, _, _, _, a0, a1, a2, a3, a4, a5, a6, a7, e1, e2, e3⟩ := hx
  rcases x with ⟨x0, x1, x2, x11, x12, x22, A, B⟩
  unfold isP at h; split at h
  · simp_all [GO]
  · simp at h
omit hc g0 hd hu in
theorem pureJ_ok {t : TM} {p q : ℝ} (h : Good K z t X) (hp : p = 0) (hq : q = 0) : GJE K z d u (pureJ t) ⟨X, p, q⟩ X :=
  ⟨0, 0, 0, 0, 0, h, hp, hq, rfl, rfl, rfl, rfl, rfl, by simp [hp], by simp [hq], by simp⟩
omit hd hu in
theorem one_ok {k : TM → Bool} (h : Eval.one c k = true) : ∃ t, Good K z t 1 ∧ k t = true := by
  obtain ⟨t, ht, -, h⟩ := con_ok hc g0 h
  refine ⟨t, ?_, h⟩; convert ht using 1; norm_num [O]

theorem sinJ_ok (hx : GJE K z d u x l X) (h : sinJ c vd vu x kj = true) :
    ∃ j, GJE K z d u j ⟨Real.sin l.v, Real.cos l.v * l.p, Real.cos l.v * l.q⟩ (Real.sin X) ∧ kj j = true := by
  have hx' := hx; obtain ⟨_, _, _, _, _, x'⟩ := hx'; have h0 := x'.h0
  unfold sinJ at h; split at h
  · rename_i t e0; rw [e0] at h0; obtain ⟨hp, h⟩ := need_iff h; obtain ⟨p1, p2, p3⟩ := isP_ok hx hp
    obtain ⟨r, hr, h⟩ := sin_ok hc g0 h0 h
    rw [p3]; exact ⟨_, pureJ_ok hr (by simp [p1]) (by simp [p2]), h⟩
  · rename_i e0; rw [e0] at h0; have h0 : l.v = 0 := h0
    obtain ⟨_, a1, h⟩ := hJ_ok hc g0 hd hu hx h
    obtain ⟨_, a2, h⟩ := s3_ok hc g0 a1 h; obtain ⟨_, a3, h⟩ := mul_ok hc g0 a1 a2 h; obtain ⟨_, a4, h⟩ := one_ok hc g0 h
    obtain ⟨j, hj, h⟩ := appJ_ok hc g0 hd hu (f0 := none) (f1 := some _) (R := some _) (F0 := 0) (Y := Real.sin X) hx rfl a4 a3 (by
      have : Real.sin X = X * Real.sinc X := by
        rcases eq_or_ne X 0 with rfl | hX
        · simp
        · rw [Real.sinc_of_ne_zero hX, mul_div_cancel₀ _ hX]
      rw [this, s3R_eq, h0, sub_zero]; ring) h
    refine ⟨j, ?_, h⟩; rw [h0]; simpa using hj
theorem cosJ_ok (hx : GJE K z d u x l X) (h : cosJ c vd vu x kj = true) :
    ∃ j, GJE K z d u j ⟨Real.cos l.v, Real.sin l.v * l.p, Real.sin l.v * l.q⟩ (Real.cos X) ∧ kj j = true := by
  have hx' := hx; obtain ⟨_, _, _, _, _, x'⟩ := hx'; have h0 := x'.h0
  unfold cosJ at h; split at h
  · rename_i t e0; rw [e0] at h0; obtain ⟨hp, h⟩ := need_iff h; obtain ⟨p1, p2, p3⟩ := isP_ok hx hp
    obtain ⟨r, hr, h⟩ := cos_ok hc g0 h0 h
    rw [p3]; exact ⟨_, pureJ_ok hr (by simp [p1]) (by simp [p2]), h⟩
  · rename_i e0; rw [e0] at h0; have h0 : l.v = 0 := h0
    obtain ⟨_, a1, h⟩ := hJ_ok hc g0 hd hu hx h
    obtain ⟨_, a2, h⟩ := scale_ok hc g0 (r := 1 / 2) (by norm_num) a1 h
    obtain ⟨_, a3, h⟩ := sinc_ok hc g0 a2 h; obtain ⟨_, a3, h⟩ := mul_ok hc g0 a3 a3 h
    obtain ⟨_, a5, h⟩ := scale_ok hc g0 (r := 1 / 2) (by norm_num) a3 h; obtain ⟨_, a4, h⟩ := one_ok hc g0 h
    obtain ⟨j, hj, h⟩ := appJ_ok hc g0 hd hu (f0 := some _) (f1 := none) (R := some _) (F1 := 0) (Y := Real.cos X) hx a4 rfl a5 (by
      rw [h0, sub_zero]; simp only [sg]
      have e1 : Real.cos X = 1 - 2 * Real.sin (X * (1 / 2)) ^ 2 := by
        rw [← Real.cos_two_mul_eq_one_sub]; congr 1; ring
      have : Real.sin (X * (1 / 2)) = X * (1 / 2) * Real.sinc (X * (1 / 2)) := by
        rcases eq_or_ne (X * (1 / 2)) 0 with hX | hX
        · rw [hX]; simp
        · rw [Real.sinc_of_ne_zero hX, mul_div_cancel₀ _ hX]
      rw [e1, this]; ring) h
    refine ⟨j, ?_, h⟩; rw [h0]; simpa using hj
theorem sincJ_ok (hx : GJE K z d u x l X) (h : sincJ c vd vu x kj = true) :
    ∃ j, GJE K z d u j ⟨Real.sinc l.v, 0, 0⟩ (Real.sinc X) ∧ kj j = true := by
  have hx' := hx; obtain ⟨_, _, _, _, _, x'⟩ := hx'; have h0 := x'.h0
  unfold sincJ at h; split at h
  · rename_i t e0; rw [e0] at h0; obtain ⟨hp, h⟩ := need_iff h; obtain ⟨p1, p2, p3⟩ := isP_ok hx hp
    obtain ⟨r, hr, h⟩ := sinc_ok hc g0 h0 h
    rw [p3]; exact ⟨_, pureJ_ok hr rfl rfl, h⟩
  · rename_i e0; rw [e0] at h0; have h0 : l.v = 0 := h0
    obtain ⟨_, a1, h⟩ := hJ_ok hc g0 hd hu hx h
    obtain ⟨_, a2, h⟩ := s3_ok hc g0 a1 h; obtain ⟨_, a4, h⟩ := one_ok hc g0 h
    obtain ⟨j, hj, h⟩ := appJ_ok hc g0 hd hu (f0 := some _) (f1 := none) (R := some _) (F1 := 0) (Y := Real.sinc X) hx a4 rfl a2 (by
      rw [s3R_eq X, h0, sub_zero]; ring) h
    refine ⟨j, ?_, h⟩; rw [h0]; simpa using hj
theorem fullJ_ok {k : TM → Bool} {t : TM} (hx : GJE K z d u x l X) (ht : Good K z t l.v) (h : fullJ c vd vu x t k = true) : ∃ r, Good K z r X ∧ k r = true := by
  obtain ⟨_, a1, h⟩ := hJ_ok hc g0 hd hu hx h
  obtain ⟨r, hr, h⟩ := add_ok hc ht a1 h
  exact ⟨r, by simpa using hr, h⟩
omit hc hd hu in
theorem posC_ok {t : TM} (h : Good K z t X) (hp : posC t = true) : 0 < X := by
  have hp : t.e + t.a + 1 ≤ 2 * c0 t := Nat.le_of_ble_eq_true hp
  obtain ⟨h1, f, hf, ha, he⟩ := h
  have h2 := c0_le g0 (t := Eval.exact t) (X := ev K z f / 2 ^ 60) ⟨h1, f, hf, ha, by
    rw [div_mul_cancel₀ _ (by positivity)]; simp [Eval.exact]⟩ rfl (by show 1 ≤ 2 * c0 t - t.a; omega)
  rw [div_mul_cancel₀ _ (by positivity)] at h2
  have h3 : ((t.e + 1 : ℕ) : ℝ) ≤ ((2 * c0 t - t.a : ℕ) : ℝ) := by exact_mod_cast (by omega : t.e + 1 ≤ 2 * c0 t - t.a)
  have h4 : ((2 * c0 t - t.a : ℕ) : ℝ) ≤ ev K z f := h2
  have h5 := (abs_le.mp he).1
  push_cast at h3
  exact pos_of_mul_pos_left (by linarith : 0 < X * 2 ^ 60) (by positivity)
theorem invJ_ok (hx : GJE K z d u x l X) (h : invJ c vd vu x kj = true) :
    ∃ j, GJE K z d u j ⟨l.v⁻¹, -(l.v⁻¹ * l.v⁻¹) * l.p, -(l.v⁻¹ * l.v⁻¹) * l.q⟩ X⁻¹ ∧ kj j = true := by
  have hx' := hx; obtain ⟨_, _, _, _, _, x'⟩ := hx'; have h0 := x'.h0
  unfold invJ at h; split at h
  · rename_i t e0; rw [e0] at h0; have h0 : Good K z t l.v := h0
    obtain ⟨i, hi, h⟩ := inv_ok hc g0 h0 h
    split at h
    · rename_i hp; obtain ⟨p1, p2, p3⟩ := isP_ok hx hp
      rw [p3]; exact ⟨_, pureJ_ok hi (by simp [p1]) (by simp [p2]), h⟩
    · obtain ⟨q0, h⟩ := need_iff h; have q0 := posC_ok g0 h0 q0
      obtain ⟨f, hf, h⟩ := fullJ_ok hc g0 hd hu hx h0 h
      obtain ⟨q1, h⟩ := need_iff h; have q1 := posC_ok g0 hf q1
      obtain ⟨_, a1, h⟩ := inv_ok hc g0 hf h; obtain ⟨_, a2, h⟩ := mul_ok hc g0 hi hi h
      obtain ⟨_, a3, h⟩ := mul_ok hc g0 a2 a1 h; obtain ⟨_, a4, h⟩ := neg_ok hc a2 h
      exact appJ_ok hc g0 hd hu (f0 := some _) (f1 := some _) (R := some _) hx hi a4 a3 (by field_simp; ring) h
  · simp at h
theorem sqrtJ_ok {n0 n1 : ℕ} (hx : GJE K z d u x l X) (h : sqrtJ c vd vu x n0 n1 kj = true) :
    ∃ j, GJE K z d u j ⟨√l.v, (√l.v + √l.v)⁻¹ * l.p, (√l.v + √l.v)⁻¹ * l.q⟩ (√X) ∧ kj j = true := by
  have hx' := hx; obtain ⟨_, _, _, _, _, x'⟩ := hx'; have h0 := x'.h0
  unfold sqrtJ at h; split at h
  · rename_i t e0; rw [e0] at h0; have h0 : Good K z t l.v := h0
    obtain ⟨i, hi, h⟩ := sqrt_ok hc g0 h0 h
    split at h
    · rename_i hp; obtain ⟨p1, p2, p3⟩ := isP_ok hx hp
      rw [p3]; exact ⟨_, pureJ_ok hi (by simp [p1]) (by simp [p2]), h⟩
    · obtain ⟨q0, h⟩ := need_iff h; have q0 := posC_ok g0 h0 q0
      obtain ⟨f, hf, h⟩ := fullJ_ok hc g0 hd hu hx h0 h
      obtain ⟨q1, h⟩ := need_iff h; have q1 := posC_ok g0 hf q1
      obtain ⟨_, a1, h⟩ := sqrt_ok hc g0 hf h; obtain ⟨_, a2, h⟩ := add_ok hc hi hi h
      obtain ⟨_, a3, h⟩ := inv_ok hc g0 a2 h; obtain ⟨_, a4, h⟩ := add_ok hc a1 hi h
      obtain ⟨_, a5, h⟩ := inv_ok hc g0 a4 h; obtain ⟨_, a6, h⟩ := mul_ok hc g0 a5 a5 h
      obtain ⟨_, a7, h⟩ := mul_ok hc g0 a3 a6 h; obtain ⟨_, a8, h⟩ := neg_ok hc a7 h
      refine appJ_ok hc g0 hd hu (f0 := some _) (f1 := some _) (R := some _) hx hi a3 a8 ?_ h
      have s0 := Real.sqrt_pos.mpr q0; have s1 := Real.sqrt_pos.mpr q1
      have t0 := Real.sq_sqrt q0.le; have t1 := Real.sq_sqrt q1.le
      generalize √l.v = a at *; generalize √X = b at *
      rw [← t0, ← t1]; field_simp; ring
  · simp at h

inductive EnvJ (K : Finset ℕ) (z : ℕ → ℝ) (d u : ℝ) : List JM → List L3 → List ℝ → Prop
  | nil : EnvJ K z d u [] [] []
  | cons {j l X js ls Xs} : GJE K z d u j l X → EnvJ K z d u js ls Xs → EnvJ K z d u (j :: js) (l :: ls) (X :: Xs)
omit hc g0 hd hu in
theorem getJ_ok {js ls Xs} (h : EnvJ K z d u js ls Xs) : ∀ {i : ℕ} {X : ℝ}, Xs[i]? = some X → GJE K z d u (getJ js i) (getL ls i) X := by
  induction h with
  | nil => intro i X h; simp at h
  | cons h1 _ ih =>
    intro i X h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact h1
    | succ i => rw [List.getElem?_cons_succ] at h; exact ih h
variable (hK : ∀ s ∈ slots, s ∈ K)
include hK
theorem asinJ_ok {hs : List (ℕ × Bool × ℕ)} (hx : GJE K z d u x l X) (h : asinJ c x hs kj = true) :
    ∃ j, GJE K z d u j ⟨Real.arcsin l.v, 0, 0⟩ (Real.arcsin X) ∧ kj j = true := by
  have hx' := hx; obtain ⟨_, _, _, _, _, x'⟩ := hx'; have h0 := x'.h0
  unfold asinJ at h; split at h
  · rename_i t e0; rw [e0] at h0; obtain ⟨hp, h⟩ := need_iff h; obtain ⟨p1, p2, p3⟩ := isP_ok hx hp
    obtain ⟨r, hr, h⟩ := asin_ok hc g0 hK h0 h
    rw [p3]; exact ⟨_, pureJ_ok hr rfl rfl, h⟩
  · simp at h
theorem stepJ_ok {sq hs js ls Xs} (he : EnvJ K z d u js ls Xs) {o : Op × ℝ} (h1 : SemC Xs o X) (h : stepJ c vd vu sq hs js kj o.1 = true) :
    ∃ j, GJE K z d u j (stepL ls o) X ∧ kj j = true := by
  cases h1 with
  | add h1 h2 => exact addJ_ok hc g0 (getJ_ok he h1) (getJ_ok he h2) h
  | @sub i j X' Y' r h1 h2 =>
    change scaleJ c (getJ js j) true O 0 (fun y => addJ c (getJ js i) y kj) = true at h
    obtain ⟨y, hy, h⟩ := scaleJ_ok hc g0 (r := 1) (n := true) (by norm_num [O]) (getJ_ok he h2) h
    obtain ⟨j, hj, h⟩ := addJ_ok hc g0 (getJ_ok he h1) hy h
    have e : X' - Y' = X' + Y' * sg true 1 := by simp only [sg]; ring
    rw [e]; exact ⟨j, hj, h⟩
  | mul h1 h2 => exact mulJ_ok hc g0 hd hu (getJ_ok he h1) (getJ_ok he h2) h
  | scale hr h1 => exact scaleJ_ok hc g0 hr (getJ_ok he h1) h
  | addc hr h1 => exact addcJ_ok hc g0 hr (getJ_ok he h1) h
  | sin h1 => exact sinJ_ok hc g0 hd hu (getJ_ok he h1) h
  | cos h1 => exact cosJ_ok hc g0 hd hu (getJ_ok he h1) h
  | sinc h1 => exact sincJ_ok hc g0 hd hu (getJ_ok he h1) h
  | inv h1 => exact invJ_ok hc g0 hd hu (getJ_ok he h1) h
  | sqrt h1 => exact sqrtJ_ok hc g0 hd hu (getJ_ok he h1) h
  | asin h1 => exact asinJ_ok hc g0 hd hu hK (getJ_ok he h1) h
theorem runJ_ok {sq hs} : ∀ {p : List (Op × ℝ)} {js ls Xs} {X : ℝ}, EnvJ K z d u js ls Xs → RunC Xs p X →
    runJ c vd vu sq hs kj (p.map Prod.fst) js = true → ∃ j, GJE K z d u j (runL p ls) X ∧ kj j = true := by
  intro p
  induction p with
  | nil => intro js ls Xs X he hr h; cases hr; cases he with | cons h1 _ => exact ⟨_, h1, h⟩
  | cons o p ih =>
    intro js ls Xs X he hr h
    cases hr with
    | cons h1 h2 =>
      obtain ⟨j, hj, h⟩ := stepJ_ok hc g0 hd hu hK he h1 h
      exact ih (.cons hj he) h2 h
end

/-- the quadratic form of the last value, positive definite with bounded coefficients -/
def QF (l : L3) (d u V : ℝ) : Prop := ∃ a b e : ℝ, V = l.v + d * l.p + u * l.q + d ^ 2 * a + d * u * b + u ^ 2 * e ∧
  0 < a ∧ b ^ 2 < 4 * a * e ∧ |a| ≤ 2 ^ 40 ∧ |e| ≤ 2 ^ 40
/-- the value and first-order part at the third variable `g` -/
def L0 (p : List (Op × ℝ)) (g : ℝ) : L3 := runL p [⟨g, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 0⟩]
theorem qf_eq {l : L3} {d u V a b e : ℝ} (h : V = l.v + d * (l.p + d * a + u * b) + u * (l.q + u * e)) :
    V = l.v + d * l.p + u * l.q + d ^ 2 * a + d * u * b + u ^ 2 * e := by linear_combination h
theorem dq_eq {a b e : ℝ} (h : 0 < a * e * sg false 4 - b * b) : b ^ 2 < 4 * a * e := by
  simp only [sg] at h; linarith [sq b]
theorem checkJ_ok {p : List (Op × ℝ)} {b sq hs} (h : checkJ (p.map Prod.fst) b sq hs = true) {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    {d u g V : ℝ} (ed : d = ((nth (0, 0) b 0).1 : ℝ) / 2 ^ 60 + ((nth (0, 0) b 0).2 : ℝ) / 2 ^ 60 * x)
    (eu : u = ((nth (0, 0) b 1).1 : ℝ) / 2 ^ 60 + ((nth (0, 0) b 1).2 : ℝ) / 2 ^ 60 * y)
    (eg : g = ((nth (0, 0) b 2).1 : ℝ) / 2 ^ 60 + ((nth (0, 0) b 2).2 : ℝ) / 2 ^ 60 * t) (hV : RunC [g, u, d] p V) : QF (L0 p g) d u V := by
  unfold checkJ at h
  obtain ⟨c, hc, e⟩ := withCst_ok fun c => var c 196 (nth (0, 0) b 0).1 (nth (0, 0) b 0).2 fun vd => var c 14 (nth (0, 0) b 1).1 (nth (0, 0) b 1).2 fun vu =>
    var c 1 (nth (0, 0) b 2).1 (nth (0, 0) b 2).2 fun g => one c fun o =>
    runJ c vd vu sq hs (posDef c) (p.map Prod.fst) [pureJ g, ⟨none, none, some o, none, none, none, none, some o⟩, ⟨none, some o, none, none, none, none, some o, none⟩]
  rw [e] at h
  have g0 := geo hx hy ht
  have hK : ∀ s ∈ slots, s ∈ K6 := fun s h => List.mem_toFinset.mpr h
  obtain ⟨_, h1, h⟩ := var_ok hc g0 hK h; obtain ⟨_, h2, h⟩ := var_ok hc g0 hK h; obtain ⟨_, h3, h⟩ := var_ok hc g0 hK h
  rw [show mono x y t 196 = x by simp [mono], ← ed] at h1
  rw [show mono x y t 14 = y by simp [mono], ← eu] at h2
  rw [show mono x y t 1 = t by simp [mono], ← eg] at h3
  obtain ⟨_, h4, h⟩ := one_ok hc g0 h
  have eU : GJE K6 (mono x y t) d u ⟨none, none, some _, none, none, none, none, some _⟩ ⟨0, 0, 1⟩ u :=
    ⟨0, 0, 0, 0, 1, rfl, rfl, h4, rfl, rfl, rfl, rfl, h4, by simp, by simp, by simp⟩
  have eD : GJE K6 (mono x y t) d u ⟨none, some _, none, none, none, none, some _, none⟩ ⟨0, 1, 0⟩ d :=
    ⟨0, 0, 0, 1, 0, rfl, h4, rfl, rfl, rfl, rfl, h4, rfl, by simp, by simp, by simp⟩
  obtain ⟨j, ⟨a, b', e', A, B, hj⟩, h⟩ := runJ_ok hc g0 h1 h2 hK (.cons (pureJ_ok h3 rfl rfl) (.cons eU (.cons eD .nil))) hV h
  have q1 := hj.h11; have q2 := hj.h12; have q3 := hj.h22
  unfold posDef at h; split at h
  · rename_i ta tb te e1 e2 e3; rw [e1] at q1; rw [e2] at q2; rw [e3] at q3
    have q1 : Good K6 _ ta a := q1; have q2 : Good K6 _ tb b' := q2; have q3 : Good K6 _ te e' := q3
    obtain ⟨s1, h⟩ := need_iff h; obtain ⟨s2, h⟩ := need_iff h; obtain ⟨s3, h⟩ := need_iff h
    obtain ⟨_, m1, h⟩ := mul_ok hc g0 q1 q3 h
    obtain ⟨_, m2, h⟩ := scale_ok hc g0 (r := 4) (by norm_num) m1 h
    obtain ⟨_, m3, h⟩ := mul_ok hc g0 q2 q2 h
    obtain ⟨_, m4, h⟩ := sub_ok hc m2 m3 h
    have p1 := positive_ok hx hy ht q1 s3
    have p2 := positive_ok hx hy ht m4 h
    have bd : ∀ {r : TM} {X : ℝ}, Good K6 (mono x y t) r X → Nat.ble (Nat.add r.a r.e) 1267650600228229401496703205376 = true → |X| ≤ 2 ^ 40 := by
      intro r X ht hs
      have hs := Nat.le_of_ble_eq_true hs; rw [show 1267650600228229401496703205376 = 2 ^ 100 by norm_num] at hs; have hs : r.a + r.e ≤ 2 ^ 100 := hs
      refine (ht.abs_le' g0).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : ((r.e + r.a : ℕ) : ℝ) ≤ ((2 ^ 100 : ℕ) : ℝ) := by exact_mod_cast (by omega : r.e + r.a ≤ 2 ^ 100)
      refine this.trans ?_; norm_num
    have s1' := bd q1 s1
    have s2' := bd q3 s2
    refine ⟨a, b', e', ?_, p1, ?_, s1', s2'⟩
    · have e := hj.eX; rw [hj.eA, hj.eB] at e; exact qf_eq e
    · exact dq_eq p2
  · simp at h
end TCHSH
#print axioms TCHSH.checkJ_ok
