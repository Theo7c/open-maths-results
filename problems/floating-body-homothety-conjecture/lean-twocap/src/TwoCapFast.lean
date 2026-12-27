import TwoCapRotate

/-! The same integer model on sign-and-magnitude numbers, proved equal to it. Only for speed: the
kernel evaluates `Nat` operations about 15 times faster than `Int` operations. -/

namespace TwoCap

/-- `p n` is `n`, `m n` is `-n` -/
inductive Z where
  | p : ℕ → Z
  | m : ℕ → Z

namespace Z

def val : Z → ℤ
  | p n => n
  | m n => -n

def ofInt : ℤ → Z
  | .ofNat n => p n
  | .negSucc n => m (Nat.succ n)

def neg : Z → Z
  | p n => m n
  | m n => p n

def mul : Z → Z → Z
  | p a, p b => p (Nat.mul a b)
  | p a, m b => m (Nat.mul a b)
  | m a, p b => m (Nat.mul a b)
  | m a, m b => p (Nat.mul a b)

def add : Z → Z → Z
  | p a, p b => p (Nat.add a b)
  | m a, m b => m (Nat.add a b)
  | p a, m b => bif Nat.ble b a then p (Nat.sub a b) else m (Nat.sub b a)
  | m b, p a => bif Nat.ble b a then p (Nat.sub a b) else m (Nat.sub b a)

def le : Z → Z → Bool
  | p a, p b => Nat.ble a b
  | m a, m b => Nat.ble b a
  | m _, p _ => true
  | p a, m b => Nat.ble (Nat.add a b) 0

def floor : Z → Z
  | p a => p (Nat.div a 1048576)
  | m a => m (Nat.div (Nat.add a 1048575) 1048576)

def ceil : Z → Z
  | p a => p (Nat.div (Nat.add a 1048575) 1048576)
  | m a => m (Nat.div a 1048576)

/-- strictly positive -/
def pos : Z → Bool
  | p a => Nat.ble 1 a
  | m _ => false

def nonneg : Z → Bool
  | p _ => true
  | m a => Nat.ble a 0

@[simp] lemma val_ofInt (x : ℤ) : (ofInt x).val = x := by
  cases x <;> simp [ofInt, val, Int.negSucc_eq]

@[simp] lemma val_neg (a : Z) : a.neg.val = -a.val := by cases a <;> simp [neg, val]

@[simp] lemma val_mul (a b : Z) : (a.mul b).val = a.val * b.val := by
  cases a <;> cases b <;> simp [mul, val]

lemma ble_iff (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

@[simp] lemma val_add (a b : Z) : (a.add b).val = a.val + b.val := by
  cases a <;> cases b <;> simp only [add, val, ble_iff, Bool.cond_decide, Nat.add_eq, Nat.sub_eq]
  · push_cast; ring
  · split_ifs <;> simp only [] <;> omega
  · split_ifs <;> simp only [] <;> omega
  · push_cast; ring

lemma le_iff (a b : Z) : a.le b = true ↔ a.val ≤ b.val := by
  cases a <;> cases b <;> simp only [le, val, Nat.ble_eq, Nat.add_eq, true_iff] <;> omega

lemma le_eq (a b : Z) : a.le b = decide (a.val ≤ b.val) := by
  rw [Bool.eq_iff_iff, le_iff, decide_eq_true_iff]

@[simp] lemma val_floor (a : Z) : a.floor.val = fl a.val := by
  cases a with
  | p a => change ((a / 1048576 : ℕ) : ℤ) = (a : ℤ) / 1048576; omega
  | m a => change -(((a + 1048575) / 1048576 : ℕ) : ℤ) = (-(a : ℤ)) / 1048576; omega

@[simp] lemma val_ceil (a : Z) : a.ceil.val = ce a.val := by
  cases a with
  | p a => change (((a + 1048575) / 1048576 : ℕ) : ℤ) = -((-(a : ℤ)) / 1048576); omega
  | m a => change -((a / 1048576 : ℕ) : ℤ) = -((- -(a : ℤ)) / 1048576); omega

lemma pos_eq (a : Z) : a.pos = decide (0 < a.val) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> simp only [pos, val, Nat.ble_eq, Bool.false_eq_true, false_iff] <;> omega

lemma nonneg_eq (a : Z) : a.nonneg = decide (0 ≤ a.val) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> simp only [nonneg, val, Nat.ble_eq, true_iff] <;> omega

def max (a b : Z) : Z := bif a.le b then b else a
def min (a b : Z) : Z := bif a.le b then a else b

@[simp] lemma val_max (a b : Z) : (a.max b).val = Max.max a.val b.val := by
  unfold max; rw [le_eq, Bool.cond_decide]; split_ifs <;> omega
@[simp] lemma val_min (a b : Z) : (a.min b).val = Min.min a.val b.val := by
  unfold min; rw [le_eq, Bool.cond_decide]; split_ifs <;> omega

lemma val_ite (P : Prop) [Decidable P] (x y : Z) :
    (if P then x else y).val = if P then x.val else y.val := apply_ite _ _ _ _

lemma val_cond (b : Bool) (x y : Z) : (bif b then x else y).val = bif b then x.val else y.val := by
  cases b <;> rfl

end Z

open Z

def scaleZ (k rl rh : Z) : Z := (k.mul (bif k.pos then rh else rl)).ceil

lemma val_scaleZ (k rl rh : Z) : (scaleZ k rl rh).val = scale k.val rl.val rh.val := by
  simp only [scaleZ, scale, val_ceil, val_mul, val_ite, pos_eq, Bool.cond_decide]

def slopeZ (T : Tables) (z0 cM Qm : Z) (l : ℕ) : Z :=
  scaleZ (((bif (ofInt T.a[l]!).le cM then p 524288 else p 0).add
      (bif (ofInt T.b[l]!).le z0 then m 524288 else p 0)).add
    (scaleZ Qm (ofInt T.r2l[l]!) (ofInt T.r2h[l]!))) (ofInt T.r2l[l]!) (ofInt T.r2h[l]!)

lemma val_slopeZ (T : Tables) (z0 cM Qm : Z) (l : ℕ) :
    (slopeZ T z0 cM Qm l).val = slope T z0.val cM.val Qm.val l := by
  simp only [slopeZ, slope, val_scaleZ, val_add, val_ite, le_eq, val_ofInt, Bool.cond_decide]
  have e1 : (p 524288).val = 524288 := rfl
  have e2 : (m 524288).val = -524288 := rfl
  have e3 : (p 0).val = 0 := rfl
  simp only [e1, e2, e3]
  congr 2
  split_ifs <;> ring

def loopDZ (U : ℕ → Z) : ℕ → ℕ → Z → Z → Z
  | 0, _, _, best => best
  | n + 1, l, cum, best => loopDZ U n (l + 1) (cum.add (U l)) (best.max (cum.add (U l)))

def loopCZ (U : ℕ → Z) (out : ℕ → Bool) : ℕ → ℕ → Z → Z
  | 0, _, cum => cum
  | n + 1, l, cum => bif out l then loopDZ U (n + 1) l cum cum else loopCZ U out n (l + 1) (cum.add (U l))

lemma val_loopDZ (U : ℕ → Z) : ∀ (n l : ℕ) (cum best : Z), (loopDZ U n l cum best).val =
    loopD (fun l => (U l).val) n l cum.val best.val := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro l cum best; simp only [loopDZ, loopD, ih, val_add, val_max]

lemma val_loopCZ (U : ℕ → Z) (out : ℕ → Bool) : ∀ (n l : ℕ) (cum : Z), (loopCZ U out n l cum).val =
    loopC (fun l => (U l).val) out n l cum.val := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro l cum
    simp only [loopCZ, loopC, val_cond, val_loopDZ, ih, val_add]
    cases out l <;> simp

def belowZ (cm : Z) : Option ℤ → Bool
  | none => true
  | some c => !((ofInt c).le cm)

lemma belowZ_eq (cm : Z) (o : Option ℤ) : belowZ cm o = below cm.val o := by
  cases o with
  | none => rfl
  | some c => simp only [belowZ, below, le_eq, val_ofInt, ← decide_not, not_le]

def reachZ (T : Tables) (z0 : Z) : ℕ → ℕ → ℕ
  | 0, l => l
  | n + 1, l => bif (z0.mul (ofInt T.rl[l]!)).le (p 1099511627776) then reachZ T z0 n (l + 1) else l

lemma reachZ_eq (T : Tables) (z0 : Z) : ∀ n l, reachZ T z0 n l = reach T z0.val n l := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro l
    simp only [reachZ, reach, ih, le_eq, val_mul, val_ofInt, Bool.cond_decide]
    rfl

def lowMulZ (s0 s1 x0 : Z) : Z := ((bif x0.nonneg then s0 else s1).mul x0).floor
def highMulZ (s0 s1 x1 : Z) : Z := ((bif x1.nonneg then s1 else s0).mul x1).ceil

@[simp] lemma val_lowMulZ (a b c : Z) : (lowMulZ a b c).val = lowMul a.val b.val c.val := by
  simp only [lowMulZ, lowMul, val_floor, val_mul, val_ite, nonneg_eq, Bool.cond_decide]
@[simp] lemma val_highMulZ (a b c : Z) : (highMulZ a b c).val = highMul a.val b.val c.val := by
  simp only [highMulZ, highMul, val_ceil, val_mul, val_ite, nonneg_eq, Bool.cond_decide]

def sqLowZ (x0 x1 : Z) : Z :=
  bif x0.nonneg then (x0.mul x0).floor else bif x1.pos then p 0 else (x1.mul x1).floor
def sqHighZ (x0 x1 : Z) : Z :=
  bif x0.nonneg then (x1.mul x1).ceil else bif x1.pos then ((x0.mul x0).max (x1.mul x1)).ceil
    else (x0.mul x0).ceil

@[simp] lemma val_sqLowZ (a b : Z) : (sqLowZ a b).val = sqLow a.val b.val := by
  simp only [sqLowZ, sqLow, val_floor, val_mul, val_ite, nonneg_eq, pos_eq, Bool.cond_decide]
  split_ifs <;> first | rfl | omega
@[simp] lemma val_sqHighZ (a b : Z) : (sqHighZ a b).val = sqHigh a.val b.val := by
  simp only [sqHighZ, sqHigh, val_ceil, val_mul, val_max, val_ite, nonneg_eq, pos_eq,
    Bool.cond_decide]
  split_ifs <;> first | rfl | omega

/-- `coefficient · (upper or lower end)`, rounded up -/
def coefZ (A lo hi : Z) : Z := (A.mul (bif A.pos then hi else lo)).ceil

lemma val_coefZ (A lo hi : Z) : (coefZ A lo hi).val =
    ce (if 0 < A.val then A.val * hi.val else A.val * lo.val) := by
  simp only [coefZ, val_ceil, val_mul, val_ite, pos_eq, Bool.cond_decide]
  split_ifs <;> rfl

def qUpZ (T : Tables) (z0 z1 x0 x1 : Z) : Z :=
  (((ofInt T.K).add (coefZ (ofInt T.A) (sqLowZ x0 x1) (sqHighZ x0 x1))).add
    (coefZ (ofInt T.B) (z0.mul z0).floor (z1.mul z1).ceil)).add
    (coefZ (ofInt T.C) (x0.mul (bif x0.nonneg then z0 else z1)).floor
      (x1.mul (bif x1.nonneg then z1 else z0)).ceil)

@[simp] lemma val_qUpZ (T : Tables) (z0 z1 x0 x1 : Z) :
    (qUpZ T z0 z1 x0 x1).val = qUp T z0.val z1.val x0.val x1.val := by
  simp only [qUpZ, qUp, val_add, val_coefZ, val_ofInt, val_sqLowZ, val_sqHighZ, val_floor, val_ceil,
    val_mul, val_ite, nonneg_eq, Bool.cond_decide, mul_ite]

def cUpZ (v0l v0h v1l v1h ex : Z) : Z := ((v0h.max v1h).max (v0l.neg.max v1l.neg)).add ex
def cLowZ (v0l v0h v1l v1h : Z) : Z :=
  bif v0l.pos && v1l.pos then v0l.min v1l
  else bif v0h.neg.pos && v1h.neg.pos then v0h.neg.min v1h.neg else p 0

def bestZ' (T : Tables) (n : ℕ) (z0 Qm v0l v0h v1l v1h : Z) : Z :=
  loopCZ (slopeZ T z0 (cUpZ v0l v0h v1l v1h (ofInt T.ex)) Qm)
    (fun l => belowZ (cLowZ v0l v0h v1l v1h) T.cs[l]!) n 0 (p 0)

def bestZ (T : Tables) (n : ℕ) (z0 z1 x0 x1 : Z) : Z :=
  bestZ' T (reachZ T z0 n 0) z0 (qUpZ T z0 z1 x0 x1)
    (((ofInt T.c00).mul z0).floor.add (lowMulZ (ofInt T.s00) (ofInt T.s01) x0))
    (((ofInt T.c01).mul z1).ceil.add (highMulZ (ofInt T.s00) (ofInt T.s01) x1))
    (((ofInt T.c10).mul z0).floor.add (lowMulZ (ofInt T.s10) (ofInt T.s11) x0))
    (((ofInt T.c11).mul z1).ceil.add (highMulZ (ofInt T.s10) (ofInt T.s11) x1))

lemma val_bestZ (T : Tables) (n : ℕ) (z0 z1 x0 x1 : Z) :
    (bestZ T n z0 z1 x0 x1).val = best T n z0.val z1.val x0.val x1.val := by
  have e1 : (p 0).val = 0 := rfl
  simp only [bestZ, bestZ', best, val_loopCZ, val_slopeZ, belowZ_eq, reachZ_eq, cUpZ, cLowZ, cUp,
    cLow, val_add, val_max, val_min, val_neg, val_ite, pos_eq, val_qUpZ, val_floor, val_ceil, val_mul,
    val_ofInt, val_lowMulZ, val_highMulZ, e1, ← Bool.decide_and, Bool.cond_decide, Left.neg_pos_iff]

namespace Cert

/-- one row, `n` cells -/
def rowZ (c : Cert) (z0 z1 lo hi : Z) : ℕ → Z
  | 0 => p 0
  | j + 1 => (c.rowZ z0 z1 lo hi j).add (bestZ c.T c.m z0 z1 (lowMulZ lo hi (ofInt c.C[j + 1]!.1))
      (highMulZ lo hi (ofInt c.C[j]!.2)))

/-- the check of one row sum -/
def rowCheck (c : Cert) (i : ℕ) (x : ℤ) : Bool :=
  let r := c.rowZ (ofInt (c.edge i)) (ofInt (c.edge (i + 1))) (ofInt c.lo[i + 1]!) (ofInt c.hi[i]!)
    (2 * c.N)
  r.le (ofInt x) && (ofInt x).le r

theorem row_of_check {c : Cert} {i : ℕ} {x : ℤ} (h : c.rowCheck i x = true) : c.row i = x := by
  simp only [rowCheck, Bool.and_eq_true, le_eq, decide_eq_true_eq, val_ofInt] at h
  have key : ∀ n, (c.rowZ (ofInt (c.edge i)) (ofInt (c.edge (i + 1))) (ofInt c.lo[i + 1]!)
      (ofInt c.hi[i]!) n).val = sumTo (c.cell i) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [rowZ, sumTo, val_add, ih, val_bestZ, val_ofInt, val_lowMulZ,
        val_highMulZ, cell]
  rw [key] at h
  exact le_antisymm h.1 h.2

end Cert
end TwoCap
