/-
Checker for the D(8) certificates. Core Lean only (no Mathlib). Its soundness is proved in Lemmas.lean and Trees.lean.

A column is an 8-bit mask: bit i = 1 means that row i has +1. Rows are 0..7; row 8 is the auxiliary
("merged") row, which receives minus the column sum. A column is valid if its sum is -2, 0 or 2.

All sets to be excluded sit in ONE ordered table `T`: first the 259 four-column roots, then the
three-, two- and one-column sets. Entry `own` is excluded by a tree that may use entries `< own`,
so the roots and the reduction to the roots are checked by the same code.
-/
namespace D8

def rows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def sgn (c i : Nat) : Int := if c.testBit i then 1 else -1
def colSum (c : Nat) : Int := (rows.map (sgn c)).sum
def isValid (c : Nat) : Bool :=
  decide (c < 256) && (colSum c == 0 || colSum c == 2 || colSum c == -2)
def allCols : List Nat := (List.range 256).filter isValid

/-! ### Relabelling: new row i := old row `perm p i`, then optional global sign reversal -/

def perm (p i : Nat) : Nat := (p >>> (3 * i)) % 8
def isPerm (p : Nat) : Bool :=
  (1 <<< perm p 0 ||| 1 <<< perm p 1 ||| 1 <<< perm p 2 ||| 1 <<< perm p 3 |||
   1 <<< perm p 4 ||| 1 <<< perm p 5 ||| 1 <<< perm p 6 ||| 1 <<< perm p 7) == 255
def pick (c p i : Nat) : Nat := ((c >>> perm p i) % 2) <<< i
def relabel (p neg c : Nat) : Nat :=
  let m := pick c p 0 ||| pick c p 1 ||| pick c p 2 ||| pick c p 3 |||
           pick c p 4 ||| pick c p 5 ||| pick c p 6 ||| pick c p 7
  if neg == 1 then 255 ^^^ m else m
def swapBits (c i j : Nat) : Nat :=
  if c.testBit i == c.testBit j then c else c ^^^ (1 <<< i) ^^^ (1 <<< j)

/-! ### Reasons -/

def zeroSum (g : List Nat) : Bool := rows.all fun i => (g.map (sgn · i)).sum == 0
def sub : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, m => if m % 2 == 1 then c :: sub cs (m / 2) else sub cs (m / 2)
def matches? (T : Array (List Nat)) (idx p neg : Nat) (g : List Nat) : Bool :=
  isPerm p && match T[idx]? with
    | some r => (g.map (relabel p neg)).isPerm r
    | none => false

/-- word = kind + 4*(neg + 2*(perm + 2^24*(idx + 2^17*mask))); kind 0: a proper part sums to zero,
kind 1: a part is a checked lemma, kind 2: a part is an earlier entry of the table -/
def reason (T B : Array (List Nat)) (own : Nat) (h : List Nat) (v w : Nat) : Bool :=
  let kind := w % 4
  let neg := (w >>> 2) % 2
  let p := (w >>> 3) % 16777216
  let idx := (w >>> 27) % 131072
  let g := sub h (w >>> 44) ++ [v]
  if kind == 0 then decide (g.length ≤ h.length) && zeroSum g
  else if kind == 1 then matches? B idx p neg g
  else decide (idx < own) && matches? T idx p neg g

/-! ### Trees -/

/-- `f` : an integer weight for each of the eight rows -/
structure Node where
  f : List Int
  kids : List Nat
  why : List Nat

/-- all valid columns `v` with `f · v < 0` (and nothing else), by a walk over the eight bits -/
def negs : List Int → Nat → Nat → Nat → Int → List Nat → List Nat
  | [], _, c, p, s, acc => if s < 0 && (decide (3 ≤ p) && decide (p ≤ 5)) then c :: acc else acc
  | x :: xs, b, c, p, s, acc =>
    negs xs (2 * b) (c + b) (p + 1) (s + x) (negs xs (2 * b) c p (s - x) acc)
def dot : List Int → Nat → Int
  | [], _ => 0
  | x :: xs, c => (if c % 2 == 1 then x else -x) + dot xs (c / 2)

def closed (sw : List (Nat × Nat)) (e : Nat) : Bool :=
  sw.all fun ij => allCols.all fun c => !e.testBit c || e.testBit (swapBits c ij.1 ij.2)
def swaps (h : List Nat) (ex : Nat) : List (Nat × Nat) :=
  rows.flatMap fun i => rows.filterMap fun j =>
    if decide (i < j) && h.all (fun c => c.testBit i == c.testBit j) && closed [(i, j)] ex
    then some (i, j) else none
def spread (y : Nat) : List (Nat × Nat) → List Nat → Nat → List Nat × Nat
  | [], q, e => (q, e)
  | ij :: sw, q, e =>
    let z := swapBits y ij.1 ij.2
    if e.testBit z then spread y sw q e else spread y sw (z :: q) (e ||| 1 <<< z)
/-- add the orbit of the queue under the swaps (fuel bounds the number of columns) -/
def orbit (sw : List (Nat × Nat)) : Nat → List Nat → Nat → Nat
  | 0, _, e => e
  | _+1, [], e => e
  | n+1, y :: q, e => let r := spread y sw q e; orbit sw n r.1 r.2

/-- children with the columns excluded for each, and the final excluded set -/
def kidsLoop (sw : List (Nat × Nat)) (h : List Nat) :
    List Nat → Nat → Option (List (List Nat × Nat) × Nat)
  | [], e => some ([], e)
  | c :: cs, e =>
    if closed sw e then
      match kidsLoop sw h cs (orbit sw 200 [c] (e ||| 1 <<< c)) with
      | some (ch, e') => some ((h ++ [c], e) :: ch, e')
      | none => none
    else none

def whys (T B : Array (List Nat)) (own : Nat) (h : List Nat) (e : Nat) : List Nat → List Nat → Bool
  | [], ws => ws.isEmpty
  | v :: vs, ws =>
    if e.testBit v then whys T B own h e vs ws
    else match ws with
      | w :: ws => reason T B own h v w && whys T B own h e vs ws
      | [] => false

def node (T B : Array (List Nat)) (own : Nat) (h : List Nat) (ex : Nat) (x : Node) :
    Option (List (List Nat × Nat)) :=
  if x.f.length == 8 && decide (0 < (h.map (dot x.f)).sum) then
    match kidsLoop (if x.kids.isEmpty then [] else swaps h ex) h x.kids ex with
    | some (ch, e) => if whys T B own h e (negs x.f 1 0 0 0 []) x.why then some ch else none
    | none => none
  else none

/-- process the records; returns the stack of sets still to be excluded -/
def run (T B : Array (List Nat)) (own : Nat) :
    List (List Nat × Nat) → List Node → Option (List (List Nat × Nat))
  | st, [] => some st
  | [], _ :: _ => none
  | (h, ex) :: st, x :: xs =>
    match node T B own h ex x with
    | none => none
    | some ch => run T B own (ch ++ st) xs

/-- one piece of the tree of entry `own`: from stack `st` to stack `st'` -/
def checkPiece (T B : Array (List Nat)) (own : Nat) (st st' : List (List Nat × Nat))
    (nodes : List Node) : Bool := run T B own st nodes == some st'

/-! ### Lemmas: replacement of several columns by one, and solved arrays -/

/-- sources and targets of the paths in a column; the auxiliary row 8 counts twice -/
def up (c : Nat) : List Nat :=
  rows.filter (fun i => c.testBit i) ++ (if colSum c == -2 then [8, 8] else [])
def dn (c : Nat) : List Nat :=
  rows.filter (fun i => !c.testBit i) ++ (if colSum c == 2 then [8, 8] else [])

/-- the net of a list of paths as one integer in base 1024 -/
def code (e : Nat × Nat) : Int :=
  ((1 <<< (10 * (9 * e.1 + e.2)) : Nat) : Int) - ((1 <<< (10 * (9 * e.2 + e.1)) : Nat) : Int)
def enc (E : List (Nat × Nat)) : Int := (E.map code).sum

def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (inserts x)

/-- `by_ = some t`: `part` can be replaced by `t`; `by_ = none`: `part` is solved.
A witness gives for each column of `part` the targets, in the order of `up`. -/
structure Lem where
  part : List Nat
  by_ : Option Nat
  wit : List (List (List Nat))

def wpaths : List Nat → List (List Nat) → Option (List (Nat × Nat))
  | [], [] => some []
  | c :: cs, q :: qs =>
    if q.isPerm (dn c) then (wpaths cs qs).map ((up c).zip q ++ ·) else none
  | _, _ => none

def checkLem (l : Lem) : Bool :=
  let got := l.wit.map fun w => (wpaths l.part w).map enc
  decide (l.part.length ≤ 150) && l.part.all isValid &&
  match l.by_ with
  | some t => isValid t && decide (1 < l.part.length) &&
      rows.all (fun i => (l.part.map (sgn · i)).sum == sgn t i) &&
      (perms (dn t)).all fun q => got.contains (some (enc ((up t).zip q)))
  | none => !l.part.isEmpty && zeroSum l.part && got.contains (some 0)

def lemParts (L : List Lem) : Array (List Nat) := (L.map (·.part)).toArray

/-- every valid single column is, up to relabelling, an entry of the table; `W` lists (index, p, neg) -/
def checkSingles (T : Array (List Nat)) (W : List (Nat × Nat × Nat)) : Bool :=
  allCols.all fun c => W.any fun w => matches? T w.1 w.2.1 w.2.2 [c]

/-! ### Parsing (no correctness needed: only the parsed data is checked) -/

def parseNats (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?
def parseNodes (s : String) : List Node :=
  (s.splitOn ";").filterMap fun r =>
    match r.splitOn "|" with
    | [f, k, w] => some ⟨(f.splitOn " ").filterMap String.toInt?, parseNats k, parseNats w⟩
    | _ => none
/-- `part|t or empty|witness/witness/…`, a witness being one `!`-separated target list per column -/
def parseLems (s : String) : List Lem :=
  (s.splitOn ";").filterMap fun r =>
    match r.splitOn "|" with
    | [p, b, w] => some ⟨parseNats p, b.toNat?, (w.splitOn "/").map fun x => (x.splitOn "!").map parseNats⟩
    | _ => none

end D8
