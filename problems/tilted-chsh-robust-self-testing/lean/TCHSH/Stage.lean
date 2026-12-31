import TCHSH.EvalJ
import Lean
/-! Splits one long run of the second checker into a chain of shorter theorems, so that the kernel needs less memory at a time.
`staged_box name prog n b sq hs` proves `checkJ prog b sq hs = true`, cutting the program every `n` steps. The state at each
cut is computed by the kernel's own evaluator and stored as a definition; the kernel then checks every piece as an ordinary
theorem, so nothing in the command itself is trusted. -/
namespace TCHSH.Eval
section
variable (c : Cst) (vd vu : TM) (sq : List Nat) (hs : List (List (Nat × Bool × Nat)))
/-- run the steps and pass the whole state on -/
def runE : List Op → List JM → (List JM → Bool) → Bool
  | [], env, K => K env
  | o :: l, env, K => stepJ c vd vu sq hs env (fun t => runE l (t :: env) K) o
theorem runJ_split (k : JM → Bool) (l : List Op) :
    ∀ (p : List Op) (env : List JM), runJ c vd vu sq hs k (p ++ l) env = runE c vd vu sq hs p env (fun e => runJ c vd vu sq hs k l e)
  | [], _ => rfl
  | o :: p, env => by
    have : (fun t => runJ c vd vu sq hs k (p ++ l) (t :: env)) = fun t => runE c vd vu sq hs p (t :: env) (fun e => runJ c vd vu sq hs k l e) :=
      funext fun t => runJ_split k l p (t :: env)
    show stepJ c vd vu sq hs env (fun t => runJ c vd vu sq hs k (p ++ l) (t :: env)) o = _
    rw [this]; rfl
end
/-- set up the constants and the first state, run `p`, and pass everything on -/
def headE (p : List Op) (b : List (Nat × Nat)) (sq : List Nat) (hs : List (List (Nat × Bool × Nat)))
    (K : Cst → TM → TM → List JM → Bool) : Bool :=
  withCst fun c => var c 196 (nth (0, 0) b 0).1 (nth (0, 0) b 0).2 fun vd => var c 14 (nth (0, 0) b 1).1 (nth (0, 0) b 1).2 fun vu =>
  var c 1 (nth (0, 0) b 2).1 (nth (0, 0) b 2).2 fun g => one c fun o =>
  runE c vd vu sq hs p [pureJ g, ⟨none, none, some o, none, none, none, none, some o⟩, ⟨none, some o, none, none, none, none, some o, none⟩] (K c vd vu)
theorem checkJ_start {prog : List Op} {b sq hs} {c : Cst} {vd vu : TM} {e : List JM}
    (h1 : ∀ K : Cst → TM → TM → List JM → Bool, headE [] b sq hs K = K c vd vu e)
    (h2 : runJ c vd vu sq hs (posDef c) (prog.drop 0) e = true) : checkJ prog b sq hs = true := by
  have s : checkJ prog b sq hs = headE [] b sq hs fun c vd vu e => runJ c vd vu sq hs (posDef c) prog e := rfl
  rw [s, h1]; exact h2
theorem runJ_cut {prog : List Op} {sq hs} {c : Cst} {vd vu : TM} {k : JM → Bool} {e e' : List JM} (m n m' : Nat) (hm : m + n = m')
    (h1 : ∀ K : List JM → Bool, runE c vd vu sq hs ((prog.drop m).take n) e K = K e')
    (h2 : runJ c vd vu sq hs k (prog.drop m') e' = true) : runJ c vd vu sq hs k (prog.drop m) e = true := by
  rw [← List.take_append_drop n (prog.drop m), runJ_split, h1, List.drop_drop, hm]; exact h2

open Lean Meta Elab Command
/-- evaluate a closed term of one of the types `Nat, TM, Option TM, JM, List JM, Cst` to a literal, keeping the constants in `keep` -/
partial def lit (keep : Array Expr) (e : Expr) : MetaM Expr := do
  if keep.contains e then return e
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  if r.isRawNatLit then return r
  if r.isAppOf ``OfNat.ofNat then return r
  let f := r.getAppFn
  let some n := f.constName? | throwError "not a literal: {f}"
  let some (.ctorInfo i) := (← getEnv).find? n | throwError "not a constructor: {n}"
  let a := r.getAppArgs
  let mut out := a.extract 0 i.numParams
  for x in a.extract i.numParams a.size do out := out.push (← lit keep x)
  return mkAppN f out
elab "staged_box " nm:ident p:ident n:num b:term:max sq:term:max hs:term:max : command => liftTermElabM do
  withOptions (Elab.async.set · false) do
  let base := (← getCurrNamespace) ++ nm.getId
  let el (t : Syntax) (ty : Expr) : TermElabM Expr := do
    let e ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let ty (s : TermElabM Syntax) : TermElabM Expr := do instantiateMVars (← Term.elabType (← s))
  let opL ← ty `(List Op)
  let prog ← el p opL
  let b ← el b (← ty `(List (Nat × Nat)))
  let sq ← el sq (← ty `(List Nat))
  let hs ← el hs (← ty `(List (List (Nat × Bool × Nat))))
  let kTy ← ty `(Cst → TM → TM → List JM → Bool)
  let kTy' ← ty `(List JM → Bool)
  let op := mkConst ``Op
  let addDef (s : Name) (v : Expr) : TermElabM Expr := do
    let t ← inferType v
    addDecl <| .defnDecl { name := base ++ s, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
    return mkConst (base ++ s)
  let addThm (s : Name) (t v : Expr) : TermElabM Expr := do
    addDecl <| .thmDecl { name := base ++ s, levelParams := [], type := t, value := v }
    return mkConst (base ++ s)
  /- `l` ends by calling its last argument, a variable `K`; return the literal arguments of that call -/
  let endArgs (K l : Expr) (keep : Array Expr) : TermElabM (Array Expr) := do
    let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) l)
    unless r.getAppFn == K do throwError "a check fails"
    r.getAppArgs.mapM fun e => (lit keep e : MetaM Expr)
  let l0 (K : Expr) := mkAppN (mkConst ``headE) #[mkApp (mkConst ``List.nil [0]) op, b, sq, hs, K]
  let args ← withLocalDeclD `K kTy fun K => endArgs K (l0 K) #[]
  let c ← addDef `c args[0]!
  let vd ← addDef `vd args[1]!
  let vu ← addDef `vu args[2]!
  let e0 ← addDef `e0 args[3]!
  let (t, v) ← withLocalDeclD `K kTy fun K => do
    return (← mkForallFVars #[K] (← mkEq (l0 K) (mkAppN K #[c, vd, vu, e0])), ← mkLambdaFVars #[K] (← mkEqRefl (l0 K)))
  let h0 ← addThm `s0 t v
  let len ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (mkApp2 (mkConst ``List.length [0]) op prog))
  let some len := len.rawNatLit? | throwError "no length"
  let drop (m : Nat) := mkApp3 (mkConst ``List.drop [0]) op (mkRawNatLit m) prog
  let pd := mkApp (mkConst ``posDef) c
  let step := n.getNat
  let mut keep := #[c, vd, vu, e0]
  let mut e := e0
  let mut m := 0
  let mut i := 0
  let mut cuts : Array (Nat × Expr × Expr × Expr) := #[]
  while m + step < len do
    i := i + 1
    let l (K : Expr) := mkAppN (mkConst ``runE) #[c, vd, vu, sq, hs, mkApp3 (mkConst ``List.take [0]) op (mkRawNatLit step) (drop m), e, K]
    let a ← withLocalDeclD `K kTy' fun K => endArgs K (l K) keep
    let e' ← addDef (.mkSimple s!"e{i}") a[0]!
    let (t, v) ← withLocalDeclD `K kTy' fun K => do
      return (← mkForallFVars #[K] (← mkEq (l K) (mkApp K e')), ← mkLambdaFVars #[K] (← mkEqRefl (l K)))
    let h ← addThm (.mkSimple s!"s{i}") t v
    cuts := cuts.push (m, e, e', h)
    keep := keep.push e'; e := e'; m := m + step
  let tr := mkConst ``Bool.true
  let mut h ← addThm `last (← mkEq (mkAppN (mkConst ``runJ) #[c, vd, vu, sq, hs, pd, drop m, e]) tr) (← mkEqRefl tr)
  for (j, a, a', h1) in cuts.reverse do
    let j' := mkRawNatLit (j + step)
    h := mkAppN (mkConst ``runJ_cut) #[prog, sq, hs, c, vd, vu, pd, a, a', mkRawNatLit j, mkRawNatLit step, j', ← mkEqRefl j', h1, h]
  let _ ← addThm .anonymous (← mkEq (mkAppN (mkConst ``checkJ) #[prog, b, sq, hs]) tr)
    (mkAppN (mkConst ``checkJ_start) #[prog, b, sq, hs, c, vd, vu, e0, h0, h])
end TCHSH.Eval
