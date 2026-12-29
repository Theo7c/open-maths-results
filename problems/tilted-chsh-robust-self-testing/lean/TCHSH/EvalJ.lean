import TCHSH.Eval
/-! Second mode of the checker, for the curves where the determinant is zero. Every quantity is written exactly as
`x0 + d*A + u*B`, `A = x1 + d*x11 + u*x12`, `B = x2 + u*x22`, with `x0, x1, x2` depending on the third variable only.
`none` stands for zero. Core Lean only; correctness is proved in `Jet.lean`. -/
namespace TCHSH.Eval
abbrev OT := Option TM
structure JM where
  x0 : OT
  x1 : OT
  x2 : OT
  x11 : OT
  x12 : OT
  x22 : OT
  A : OT
  B : OT
section
variable (c : Cst) (vd vu : TM)
def addO (a b : OT) (k : OT → Bool) : Bool :=
  match a with | none => k b | some x => match b with | none => k (some x) | some y => add c x y fun r => k (some r)
def mulO (a b : OT) (k : OT → Bool) : Bool :=
  match a with | none => k none | some x => match b with | none => k none | some y => mul c x y fun r => k (some r)
def scaleO (a : OT) (n : Bool) (m d : Nat) (k : OT → Bool) : Bool :=
  match a with | none => k none | some x => scale c x n m d fun r => k (some r)
def mkJ (x0 x1 x2 x11 x12 x22 : OT) (k : JM → Bool) : Bool :=
  mulO c (some vd) x11 fun p => mulO c (some vu) x12 fun q => addO c x1 p fun s => addO c s q fun A =>
  mulO c (some vu) x22 fun t => addO c x2 t fun B => k ⟨x0, x1, x2, x11, x12, x22, A, B⟩
def addJ (x y : JM) (k : JM → Bool) : Bool :=
  addO c x.x0 y.x0 fun x0 => addO c x.x1 y.x1 fun x1 => addO c x.x2 y.x2 fun x2 => addO c x.x11 y.x11 fun x11 =>
  addO c x.x12 y.x12 fun x12 => addO c x.x22 y.x22 fun x22 => addO c x.A y.A fun A => addO c x.B y.B fun B =>
  k ⟨x0, x1, x2, x11, x12, x22, A, B⟩
def scaleJ (x : JM) (n : Bool) (m d : Nat) (k : JM → Bool) : Bool :=
  scaleO c x.x0 n m d fun x0 => scaleO c x.x1 n m d fun x1 => scaleO c x.x2 n m d fun x2 => scaleO c x.x11 n m d fun x11 =>
  scaleO c x.x12 n m d fun x12 => scaleO c x.x22 n m d fun x22 => scaleO c x.A n m d fun A => scaleO c x.B n m d fun B =>
  k ⟨x0, x1, x2, x11, x12, x22, A, B⟩
def addcJ (x : JM) (n : Bool) (m d : Nat) (k : JM → Bool) : Bool :=
  match x.x0 with
  | none => con c 0 fun z => addc c z n m d fun r => k { x with x0 := some r }
  | some z => addc c z n m d fun r => k { x with x0 := some r }
def mulJ (x y : JM) (k : JM → Bool) : Bool :=
  mulO c x.x0 y.x0 fun z0 =>
  mulO c x.x0 y.x1 fun p => mulO c x.x1 y.x0 fun q => addO c p q fun z1 =>
  mulO c x.x0 y.x2 fun p => mulO c x.x2 y.x0 fun q => addO c p q fun z2 =>
  mulO c x.x0 y.x11 fun p => mulO c x.x11 y.x0 fun q => mulO c x.A y.A fun r => addO c p q fun s => addO c s r fun z11 =>
  mulO c x.x0 y.x12 fun p => mulO c x.x12 y.x0 fun q => mulO c x.A y.B fun r => mulO c x.B y.A fun t =>
    addO c p q fun s => addO c s r fun s => addO c s t fun z12 =>
  mulO c x.x0 y.x22 fun p => mulO c x.x22 y.x0 fun q => mulO c x.B y.B fun r => addO c p q fun s => addO c s r fun z22 =>
  mkJ c vd vu z0 z1 z2 z11 z12 z22 k
/-- `f0 + f1 h + R h^2` where `h = d*A + u*B` -/
def appJ (x : JM) (f0 f1 R : OT) (k : JM → Bool) : Bool :=
  mulO c f1 x.x1 fun z1 => mulO c f1 x.x2 fun z2 =>
  mulO c R x.A fun ra => mulO c ra x.A fun aa => mulO c ra x.B fun ab => addO c ab ab fun ab2 => mulO c R x.B fun rb => mulO c rb x.B fun bb =>
  mulO c f1 x.x11 fun p => addO c p aa fun z11 => mulO c f1 x.x12 fun p => addO c p ab2 fun z12 => mulO c f1 x.x22 fun p => addO c p bb fun z22 =>
  mkJ c vd vu f0 z1 z2 z11 z12 z22 k
def hJ (x : JM) (k : TM → Bool) : Bool :=
  mulO c (some vd) x.A fun p => mulO c (some vu) x.B fun q => addO c p q fun h => match h with | none => false | some h => k h
def s3Co : List (Bool × Nat) := [(false, 0), (true, 0), (false, 0), (true, 9), (false, 3241), (true, 881658), (false, 185148170), (true, 28883114493), (false, 3177142594265), (true, 228754266787073), (false, 9607679205057058), (true, 192153584101141163)]
/-- `(sinc x - 1) / x^2` -/
def s3 (x : TM) (k : TM → Bool) : Bool := small x <| mul c x x fun z => con c 0 fun r => series c z s3Co r k
def isP (x : JM) : Bool :=
  match x.x1, x.x2, x.x11, x.x12, x.x22, x.A, x.B with | none, none, none, none, none, none, none => true | _, _, _, _, _, _, _ => false
def pureJ (t : TM) : JM := ⟨some t, none, none, none, none, none, none, none⟩
def one (k : TM → Bool) : Bool := con c O k
def sinJ (x : JM) (k : JM → Bool) : Bool :=
  match x.x0 with
  | some t => need (isP x) (sin c t fun r => k (pureJ r))
  | none => hJ c vd vu x fun h => s3 c h fun s => mul c h s fun R => one c fun o => appJ c vd vu x none (some o) (some R) k
def cosJ (x : JM) (k : JM → Bool) : Bool :=
  match x.x0 with
  | some t => need (isP x) (cos c t fun r => k (pureJ r))
  | none => hJ c vd vu x fun h => scale c h false 576460752303423488 0 fun h2 => sinc c h2 fun s => mul c s s fun s =>
    scale c s true 576460752303423488 0 fun R => one c fun o => appJ c vd vu x (some o) none (some R) k
def sincJ (x : JM) (k : JM → Bool) : Bool :=
  match x.x0 with
  | some t => need (isP x) (sinc c t fun r => k (pureJ r))
  | none => hJ c vd vu x fun h => s3 c h fun R => one c fun o => appJ c vd vu x (some o) none (some R) k
def asinJ (x : JM) (h : List (Nat × Bool × Nat)) (k : JM → Bool) : Bool :=
  match x.x0 with
  | some t => need (isP x) (asin c t h fun r => k (pureJ r))
  | none => false
def fullJ (x : JM) (t : TM) (k : TM → Bool) : Bool := hJ c vd vu x fun h => add c t h k
/-- a cheap sufficient test for positivity -/
def posC (t : TM) : Bool := Nat.ble (Nat.add (Nat.add t.e t.a) 1) (Nat.mul 2 (c0 t))
def invJ (x : JM) (k : JM → Bool) : Bool :=
  match x.x0 with
  | some t => inv c t fun i => match isP x with
    | true => k (pureJ i)
    | false => need (posC t) <| fullJ c vd vu x t fun f => need (posC f) <| inv c f fun j => mul c i i fun i2 => mul c i2 j fun R => neg c i2 fun f1 =>
      appJ c vd vu x (some i) (some f1) (some R) k
  | none => false
def sqrtJ (x : JM) (h0 h1 : Nat) (k : JM → Bool) : Bool :=
  match x.x0 with
  | some t => sqrt c t h0 fun y0 => match isP x with
    | true => k (pureJ y0)
    | false => need (posC t) <| fullJ c vd vu x t fun f => need (posC f) <| sqrt c f h1 fun y => add c y0 y0 fun t => inv c t fun i => add c y y0 fun t => inv c t fun j =>
      mul c j j fun jj => mul c i jj fun R => neg c R fun R => appJ c vd vu x (some y0) (some i) (some R) k
  | none => false
def getJ : List JM → Nat → JM
  | [], _ => pureJ ⟨0, 0, 0⟩
  | x :: _, 0 => x
  | _ :: l, n + 1 => getJ l n
def stepJ (sq : List Nat) (hs : List (List (Nat × Bool × Nat))) (env : List JM) (k : JM → Bool) : Op → Bool
  | .add i j => addJ c (getJ env i) (getJ env j) k
  | .sub i j => scaleJ c (getJ env j) true O 0 fun y => addJ c (getJ env i) y k
  | .mul i j => mulJ c vd vu (getJ env i) (getJ env j) k
  | .scale i n m d => scaleJ c (getJ env i) n m d k
  | .addc i n m d => addcJ c (getJ env i) n m d k
  | .sin i => sinJ c vd vu (getJ env i) k
  | .cos i => cosJ c vd vu (getJ env i) k
  | .sinc i => sincJ c vd vu (getJ env i) k
  | .inv i => invJ c vd vu (getJ env i) k
  | .sqrt i h => sqrtJ c vd vu (getJ env i) (nth 0 sq (2 * h)) (nth 0 sq (2 * h + 1)) k
  | .asin i h => asinJ c (getJ env i) (nth [] hs h) k
def runJ (sq : List Nat) (hs : List (List (Nat × Bool × Nat))) (k : JM → Bool) : List Op → List JM → Bool
  | [], env => k (getJ env 0)
  | o :: l, env => stepJ c vd vu sq hs env (fun t => runJ sq hs k l (t :: env)) o
/-- the quadratic part is positive definite, and its coefficients are not huge -/
def posDef (j : JM) : Bool :=
  match j.x11, j.x12, j.x22 with
  | some a, some b, some d => need (small' a.a a.e) <| need (small' d.a d.e) <| need (positive a) <| mul c a d fun p => scale c p false 4611686018427387904 0 fun p =>
    mul c b b fun q => sub c p q positive
  | _, _, _ => false
where small' (a e : Nat) : Bool := Nat.ble (Nat.add a e) 1267650600228229401496703205376
end
def checkJ (prog : List Op) (b : List (Nat × Nat)) (sq : List Nat) (hs : List (List (Nat × Bool × Nat))) : Bool :=
  withCst fun c => var c 196 (nth (0, 0) b 0).1 (nth (0, 0) b 0).2 fun vd => var c 14 (nth (0, 0) b 1).1 (nth (0, 0) b 1).2 fun vu =>
  var c 1 (nth (0, 0) b 2).1 (nth (0, 0) b 2).2 fun g => one c fun o =>
  runJ c vd vu sq hs (posDef c) prog [pureJ g, ⟨none, none, some o, none, none, none, none, some o⟩, ⟨none, some o, none, none, none, none, some o, none⟩]
end TCHSH.Eval
