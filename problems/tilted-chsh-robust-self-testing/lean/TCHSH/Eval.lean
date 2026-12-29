/-! The box checker. A quantity is a polynomial of degree at most 6 in three scaled variables, packed into one number
with 160-bit slots (coefficients in units of `2^-60`, each stored with offset `2^159`), plus an error bound.
Only `Nat` arithmetic that Lean's kernel does quickly is used on the large numbers. Correctness is NOT proved in this file. -/
namespace TCHSH.Eval

/-- evaluate `n` fully before continuing -/
def force {A : Type} (n : Nat) (k : Nat → A) : A := Nat.rec (k 0) (fun m _ => k (m + 1)) n

structure TM where
  U : Nat
  e : Nat
  a : Nat

/-- masks and offsets, computed once per box -/
structure Cst where
  be : Nat
  be2 : Nat
  M : Nat
  kap : Nat
  C : Nat
  bd : Nat

abbrev w : Nat := 160
abbrev O : Nat := 1152921504606846976
abbrev H : Nat := 730750818665451459101842416358141509827966271488
abbrev S : Nat := 1461501637330902918203684832716283019655932542975

def slots : List Nat :=
  (List.range 7).flatMap fun i => (List.range (7 - i)).flatMap fun j => (List.range (7 - i - j)).map fun k => (i * 14 + j) * 14 + k

def withCst {A : Type} (k : Cst → A) : A :=
  force (slots.foldl (fun r m => Nat.add r (Nat.pow 2 (160 * m))) 0) fun kr =>
  force (Nat.div (Nat.sub (Nat.pow 2 2080) 1) S) fun r1 =>
  force (Nat.mul r1 (Nat.div (Nat.sub (Nat.pow 2 29120) 1) (Nat.sub (Nat.pow 2 2240) 1))) fun r2 =>
  force (Nat.mul r2 (Nat.div (Nat.sub (Nat.pow 2 407680) 1) (Nat.sub (Nat.pow 2 31360) 1))) fun ar =>
  force (Nat.mul kr H) fun be => force (Nat.sub ar kr) fun dr =>
  force (Nat.add (Nat.mul be be) (Nat.mul ar H)) fun be2 => force (Nat.mul kr (Nat.sub (Nat.pow 2 100) 1)) fun M =>
  force (Nat.mul kr (Nat.sub H (Nat.pow 2 99))) fun kap => force (Nat.mul dr S) fun C => force (Nat.mul dr H) fun bd =>
  k ⟨be, be2, M, kap, C, bd⟩

/-- continue only if `b` holds -/
def need (b : Bool) (k : Bool) : Bool := match b with | true => k | false => false
section ops
variable (c : Cst)

/-- sum of the sizes of all coefficients, for offset `b` -/
def asum (U b : Nat) (k : Nat → Bool) : Bool :=
  force (Nat.land U b) fun t => force (Nat.sub t (Nat.shiftRight t 159)) fun m =>
  force (Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land U m)) b) U) S) k
def pack (U e : Nat) (k : TM → Bool) : Bool := force U fun U => force e fun e => asum U c.be fun a => k ⟨U, e, a⟩
def fin (V e : Nat) (k : TM → Bool) : Bool :=
  pack c (Nat.add (Nat.land (Nat.shiftRight V 60) c.M) c.kap) (Nat.add e 84) k
def add (x y : TM) (k : TM → Bool) : Bool :=
  need (Nat.ble (Nat.add x.a y.a) (Nat.sub H 1)) <| pack c (Nat.sub (Nat.add x.U y.U) c.be) (Nat.add x.e y.e) k
def sub (x y : TM) (k : TM → Bool) : Bool :=
  need (Nat.ble (Nat.add x.a y.a) (Nat.sub H 1)) <| pack c (Nat.sub (Nat.add x.U c.be) y.U) (Nat.add x.e y.e) k
def neg (x : TM) (k : TM → Bool) : Bool := force (Nat.sub (Nat.mul 2 c.be) x.U) fun U => k ⟨U, x.e, x.a⟩
def scale (x : TM) (n : Bool) (m d : Nat) (k : TM → Bool) : Bool :=
  need (Nat.ble (Nat.mul x.a m) (Nat.sub H 1)) <|
  force (Nat.sub (Nat.add (Nat.mul x.U m) c.be) (Nat.mul c.be m)) fun V =>
  fin c V (Nat.add (Nat.div (Nat.add (Nat.mul x.e (Nat.add m d)) (Nat.mul x.a d)) O) 1) fun r =>
  match n with | true => neg c r k | false => k r
def mul (x y : TM) (k : TM → Bool) : Bool :=
  need (Nat.ble (Nat.mul x.a y.a) (Nat.sub H 1)) <|
  force (Nat.sub (Nat.add (Nat.mul x.U y.U) c.be2) (Nat.mul c.be (Nat.add x.U y.U))) fun V =>
  asum (Nat.land V c.C) c.bd fun cut =>
  fin c V (Nat.add (Nat.div (Nat.add (Nat.add cut (Nat.mul x.a y.e)) (Nat.add (Nat.mul y.a x.e) (Nat.mul x.e y.e))) O) 1) k
def addc (x : TM) (n : Bool) (m d : Nat) (k : TM → Bool) : Bool :=
  need (Nat.ble (Nat.add x.a m) (Nat.sub H 1)) <| pack c (match n with | true => Nat.sub x.U m | false => Nat.add x.U m) (Nat.add x.e d) k
def con (m : Nat) (k : TM → Bool) : Bool := force m fun m => need (Nat.ble m (Nat.sub H 1)) <| force (Nat.add c.be m) fun U => k ⟨U, 0, m⟩
def memb (s : Nat) : List Nat → Bool
  | [] => false
  | x :: l => match Nat.beq x s with | true => true | false => memb s l
/-- add `± m` times the monomial in slot `s` -/
def addm (x : TM) (s : Nat) (n : Bool) (m : Nat) (k : TM → Bool) : Bool :=
  need (memb s slots) <| need (Nat.ble (Nat.add x.a m) (Nat.sub H 1)) <| force (Nat.mul m (Nat.pow 2 (160 * s))) fun v =>
  pack c (match n with | true => Nat.sub x.U v | false => Nat.add x.U v) x.e k
def poly : List (Nat × Bool × Nat) → TM → (TM → Bool) → Bool
  | [], r, k => k r
  | t :: l, r, k => addm c r t.1 t.2.1 t.2.2 fun r => poly l r k
def series (z : TM) : List (Bool × Nat) → TM → (TM → Bool) → Bool
  | [], r, k => k r
  | q :: l, r, k => mul c r z fun t => addc c t q.1 q.2 1 fun r => series z l r k
def small (x : TM) (k : Bool) : Bool := need (Nat.ble (Nat.add x.a x.e) 1844674407370955161) k
end ops

def sincCo : List (Bool × Nat) := [(true, 0), (false, 0), (true, 9), (false, 3241), (true, 881658), (false, 185148170), (true, 28883114493), (false, 3177142594265), (true, 228754266787073), (false, 9607679205057058), (true, 192153584101141163), (false, 1152921504606846976)]
def cosCo : List (Bool × Nat) := [(false, 0), (true, 0), (false, 0), (true, 180), (false, 55104), (true, 13224869), (false, 2406926208), (true, 317714259426), (false, 28594283348384), (true, 1601279867509510), (false, 48038396025285291), (true, 576460752303423488), (false, 1152921504606846976)]

section ops2
variable (c : Cst)
def sinc (x : TM) (k : TM → Bool) : Bool := small x <| mul c x x fun z => con c 0 fun r => series c z sincCo r k
def sin (x : TM) (k : TM → Bool) : Bool := sinc c x fun s => mul c s x k
def cos (x : TM) (k : TM → Bool) : Bool := small x <| mul c x x fun z => con c 0 fun r => series c z cosCo r k
/-- constant coefficient (used where it is positive) -/
def c0 (x : TM) : Nat := Nat.sub (Nat.land x.U S) H
def exact (x : TM) : TM := ⟨x.U, 0, x.a⟩
def invStep (x two : TM) : Nat → TM → (TM → Bool) → Bool
  | 0, r, k => k r
  | n + 1, r, k => mul c x r fun t => sub c two t fun t => mul c r t fun r => invStep x two n (exact r) k
def inv (x : TM) (k : TM → Bool) : Bool :=
  con c (Nat.mul 2 O) fun two => con c O fun one => con c (Nat.div (Nat.mul O O) (c0 x)) fun r =>
  invStep c x two 3 (exact r) fun r => mul c x r fun t => sub c one t fun z => force (Nat.add z.e z.a) fun d =>
  need (Nat.ble (Nat.mul 2 d) O) <| force (Nat.add (Nat.div (Nat.mul (Nat.mul 2 r.a) d) O) 1) fun e => k ⟨r.U, e, r.a⟩
def sqrtStep (x three : TM) : Nat → TM → (TM → Bool) → Bool
  | 0, y, k => k y
  | n + 1, y, k => mul c y y fun t => mul c x t fun t => sub c three t fun t => mul c y t fun t =>
    scale c t false 576460752303423488 0 fun y => sqrtStep x three n (exact y) k
/-- `y0` is a hint for `1/√x`; the result is checked by squaring -/
def sqrt (x : TM) (y0 : Nat) (k : TM → Bool) : Bool :=
  con c (Nat.mul 3 O) fun three => con c y0 fun y => sqrtStep c x three 3 (exact y) fun y => mul c x y fun r =>
  mul c (exact r) (exact r) fun t => sub c t x fun z => force (Nat.sub (Nat.mul 2 (c0 r)) r.a) fun m =>
  need (Nat.ble 1 m) <| force (Nat.add (Nat.div (Nat.mul (Nat.add z.e z.a) O) m) 1) fun e => k ⟨r.U, e, r.a⟩
/-- `h` is a hint for the arcsine, checked by its sine -/
def asin (x : TM) (h : List (Nat × Bool × Nat)) (k : TM → Bool) : Bool :=
  con c 0 fun r => poly c h (exact r) fun r => need (Nat.ble r.a 1037629354146162278) <|
  sin c r fun t => sub c t x fun z => need (Nat.ble (Nat.mul 20 (Nat.add z.e z.a)) O) <|
  force (Nat.mul 2 (Nat.add z.e z.a)) fun e => k ⟨r.U, e, r.a⟩
/-- variable `slot` running over centre `m` ± `r` -/
def var (slot m r : Nat) (k : TM → Bool) : Bool := con c m fun t => addm c t slot false r k
end ops2

/-- one step of a straight-line program; numbers count back from the latest result -/
inductive Op where
  | add (i j : Nat) | sub (i j : Nat) | mul (i j : Nat)
  | scale (i : Nat) (n : Bool) (m d : Nat) | addc (i : Nat) (n : Bool) (m d : Nat)
  | sin (i : Nat) | cos (i : Nat) | sinc (i : Nat) | inv (i : Nat) | sqrt (i h : Nat) | asin (i h : Nat)

def get : List TM → Nat → TM
  | [], _ => ⟨0, 0, 0⟩
  | x :: _, 0 => x
  | _ :: l, n + 1 => get l n
def nth {A : Type} (d : A) : List A → Nat → A
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, n + 1 => nth d l n

def step (c : Cst) (sq : List Nat) (hs : List (List (Nat × Bool × Nat))) (env : List TM) (k : TM → Bool) : Op → Bool
  | .add i j => add c (get env i) (get env j) k
  | .sub i j => sub c (get env i) (get env j) k
  | .mul i j => mul c (get env i) (get env j) k
  | .scale i n m d => scale c (get env i) n m d k
  | .addc i n m d => addc c (get env i) n m d k
  | .sin i => sin c (get env i) k
  | .cos i => cos c (get env i) k
  | .sinc i => sinc c (get env i) k
  | .inv i => inv c (get env i) k
  | .sqrt i h => sqrt c (get env i) (nth 0 sq h) k
  | .asin i h => asin c (get env i) (nth [] hs h) k

def run (c : Cst) (sq : List Nat) (hs : List (List (Nat × Bool × Nat))) (k : TM → Bool) : List Op → List TM → Bool
  | [], env => k (get env 0)
  | o :: l, env => step c sq hs env (fun t => run c sq hs k l (t :: env)) o

/-! Positivity of the final polynomial from its Bernstein coefficients (times `60^3`). -/
def lin : List Int → List (List Int) → List Int → List Int
  | a :: as, v :: vs, acc => lin as vs (List.zipWith (fun x y => x + a * y) acc v)
  | _, _, acc => acc
def bmat : List (List Int) := [[60, -60, 60, -60, 60, -60, 60], [60, -40, 20, 0, -20, 40, -60], [60, -20, -4, 12, -4, -20, 60], [60, 0, -12, 0, 12, 0, -60], [60, 20, -4, -12, -4, 20, 60], [60, 40, 20, 0, -20, -40, -60], [60, 60, 60, 60, 60, 60, 60]]
def z49 : List Int := List.replicate 49 0
def z7 : List Int := List.replicate 7 0
def coef (U i j k : Nat) : Int :=
  match Nat.ble (Nat.add (Nat.add i j) k) 6 with
  | true => Int.subNatNat (Nat.land (Nat.shiftRight U (160 * ((i * 14 + j) * 14 + k))) S) H
  | false => 0
def chunks : Nat → List Int → List (List Int)
  | 0, _ => []
  | n + 1, l => l.take 7 :: chunks n (l.drop 7)
def forceI {A : Type} (n : Int) (k : Int → A) : A :=
  match n with | .ofNat n => force n fun n => k (.ofNat n) | .negSucc n => force n fun n => k (.negSucc n)
def forceL {A : Type} : List Int → (List Int → A) → A
  | [], k => k []
  | x :: l, k => forceI x fun x => forceL l fun l => k (x :: l)
def forceLL {A : Type} : List (List Int) → (List (List Int) → A) → A
  | [], k => k []
  | x :: l, k => forceL x fun x => forceLL l fun l => k (x :: l)
def linF (k : List Int → Bool) : List Int → List (List Int) → List Int → Bool
  | a :: as, v :: vs, acc => forceL (List.zipWith (fun x y => x + a * y) acc v) fun acc => linF k as vs acc
  | _, _, acc => k acc
def allRows (p : List Int → Bool) (z : List Int) (T : List (List Int)) : List (List Int) → Bool
  | [] => true
  | r :: rs => match linF p r T z with | true => allRows p z T rs | false => false
def big (b : Int) : List Int → Bool
  | [] => true
  | x :: l => match x with | .ofNat n => (match Int.toNat b with | m => match Nat.ble m n with | true => big b l | false => false) | .negSucc _ => false
def positive (t : TM) : Bool :=
  forceLL ((List.range 7).map fun i => (List.range 7).flatMap fun j => (List.range 7).map fun k => coef t.U i j k) fun T =>
  force (216000 * t.e + 1) fun b =>
  allRows (fun v => forceLL (chunks 7 v) fun T => allRows (fun v => forceLL (v.map fun x => [x]) fun T =>
    allRows (big b) [0] T bmat) z7 T bmat) z49 T bmat

def vars (c : Cst) (b : List (Nat × Nat)) (k : List TM → Bool) : Bool :=
  var c 196 (nth (0, 0) b 0).1 (nth (0, 0) b 0).2 fun x => var c 14 (nth (0, 0) b 1).1 (nth (0, 0) b 1).2 fun y =>
  var c 1 (nth (0, 0) b 2).1 (nth (0, 0) b 2).2 fun z => k [z, y, x]

def checkBox (prog : List Op) (b : List (Nat × Nat)) (sq : List Nat) (hs : List (List (Nat × Bool × Nat))) (p : TM → Bool) : Bool :=
  withCst fun c => vars c b fun env => run c sq hs p prog env
end TCHSH.Eval
