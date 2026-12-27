/-! Integer model of the inner loops of `verify` in `sharp-ends-work/twocap2.js`.
Pure definitions, no Mathlib and no claims. `Int./` rounds down for a positive divisor, like `Math.floor`. -/

namespace TwoCap

/-- `Math.floor(x/S)` -/
def fl (x : Int) : Int := x / 1048576
/-- `Math.ceil(x/S)` -/
def ce (x : Int) : Int := -((-x) / 1048576)

/-- The integers that `verify` computes once per parameter cell (`cs = none` is `Infinity`). -/
structure Tables where
  A : Int
  B : Int
  C : Int
  a : Array Int
  b : Array Int
  rl : Array Int
  r2l : Array Int
  r2h : Array Int
  cs : Array (Option Int)
  ex : Int
  c00 : Int
  c01 : Int
  s00 : Int
  s01 : Int
  c10 : Int
  c11 : Int
  s10 : Int
  s11 : Int
  deriving DecidableEq

/-- the variable `K` of the program -/
def Tables.K (T : Tables) : Int := -(T.A + T.B) / 3

/-- multiply by `r²`, taken at the end that makes the product larger, and round up -/
def scale (k rl rh : Int) : Int := ce (k * (if 0 < k then rh else rl))

/-- what is added to `cum` for shell `l` -/
def slope (T : Tables) (z0 cM Qm : Int) (l : Nat) : Int :=
  scale ((if T.a[l]! ≤ cM then 524288 else 0) - (if T.b[l]! ≤ z0 then 524288 else 0)
    + scale Qm T.r2l[l]! T.r2h[l]!) T.r2l[l]! T.r2h[l]!

/-- the test `cm < cs[l]` -/
def below (cm : Int) : Option Int → Bool
  | none => true
  | some c => decide (cm < c)

/-- the loop over shells after `inC` has become false; `n` shells remain -/
def loopD (U : Nat → Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, best => best
  | n + 1, l, cum, best => loopD U n (l + 1) (cum + U l) (max best (cum + U l))

/-- the loop over shells while `inC` is true -/
def loopC (U : Nat → Int) (out : Nat → Bool) : Nat → Nat → Int → Int
  | 0, _, cum => cum
  | n + 1, l, cum => if out l then loopD U (n + 1) l cum cum else loopC U out n (l + 1) (cum + U l)

/-- `while(ls<m&&z0*rl[ls]<=S*S)ls++` -/
def reach (T : Tables) (z0 : Int) : Nat → Nat → Nat
  | 0, l => l
  | n + 1, l => if z0 * T.rl[l]! ≤ 1048576 * 1048576 then reach T z0 n (l + 1) else l

/-- lower and upper ends of `s*x` for `x ∈ [x0,x1]`, `s ∈ [s0,s1]`, `0 ≤ s0`, as in `v0l`, `v0h`, … -/
def lowMul (s0 s1 x0 : Int) : Int := fl ((if 0 ≤ x0 then s0 else s1) * x0)
def highMul (s0 s1 x1 : Int) : Int := ce ((if 0 ≤ x1 then s1 else s0) * x1)

def sqLow (x0 x1 : Int) : Int := if 0 ≤ x0 then fl (x0 * x0) else if x1 ≤ 0 then fl (x1 * x1) else 0
def sqHigh (x0 x1 : Int) : Int :=
  if 0 ≤ x0 then ce (x1 * x1) else if x1 ≤ 0 then ce (x0 * x0) else ce (max (x0 * x0) (x1 * x1))

/-- the upper bound `Qm` of the quadratic form -/
def qUp (T : Tables) (z0 z1 x0 x1 : Int) : Int :=
  let p0 := if 0 ≤ x0 then x0 * z0 else x0 * z1
  let p1 := if 0 ≤ x1 then x1 * z1 else x1 * z0
  T.K + ce (if 0 < T.A then T.A * sqHigh x0 x1 else T.A * sqLow x0 x1)
    + ce (if 0 < T.B then T.B * ce (z1 * z1) else T.B * fl (z0 * z0))
    + ce (if 0 < T.C then T.C * ce p1 else T.C * fl p0)

/-- the upper bound `cM` of `|θ·u1|` -/
def cUp (T : Tables) (z0 z1 x0 x1 : Int) : Int :=
  let v0l := fl (T.c00 * z0) + lowMul T.s00 T.s01 x0
  let v0h := ce (T.c01 * z1) + highMul T.s00 T.s01 x1
  let v1l := fl (T.c10 * z0) + lowMul T.s10 T.s11 x0
  let v1h := ce (T.c11 * z1) + highMul T.s10 T.s11 x1
  max (max v0h v1h) (max (-v0l) (-v1l)) + T.ex

/-- the lower bound `cm` of `|θ·u1|` -/
def cLow (T : Tables) (z0 z1 x0 x1 : Int) : Int :=
  let v0l := fl (T.c00 * z0) + lowMul T.s00 T.s01 x0
  let v0h := ce (T.c01 * z1) + highMul T.s00 T.s01 x1
  let v1l := fl (T.c10 * z0) + lowMul T.s10 T.s11 x0
  let v1h := ce (T.c11 * z1) + highMul T.s10 T.s11 x1
  if 0 < v0l ∧ 0 < v1l then min v0l v1l
  else if v0h < 0 ∧ v1h < 0 then min (-v0h) (-v1h) else 0

/-- The value `best` that `verify` adds to `tot` for one sphere cell, `m` shells. -/
def best (T : Tables) (m : Nat) (z0 z1 x0 x1 : Int) : Int :=
  let cM := cUp T z0 z1 x0 x1
  let cm := cLow T z0 z1 x0 x1
  let Qm := qUp T z0 z1 x0 x1
  loopC (slope T z0 cM Qm) (fun l => below cm T.cs[l]!) (reach T z0 m 0) 0 0

end TwoCap
