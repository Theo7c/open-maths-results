import AIM397.Challenge
import Final
import AIM397.Isospectral

/-! Audit only.  For all 19 frozen theorems: the proof has literally the frozen statement and uses
no axiom beyond the three standard ones.  Any failure is an error. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let groups : List (Name × List Name) :=
    [(`AIM397.Foundations, [`gamma_pos, `integrand_integrable, `theorem_A, `theorem_A', `theorem_Q,
        `sanity_series, `sanity_shift, `sanity_strictMono, `sanity_constants]),
     (`AIM397.Isospectral, [`theorem_B, `theorem_C, `theorem_C_orders, `theorem_D,
        `target_iff_strict, `target_iff_Linfty]),
     (`AIM397.Assembly, [`theorem_M']),
     (`AIM397.Final, [`theorem_M, `theorem_N, `theorem_N_not_target])]
  let mut count := 0
  for (ns, names) in groups do
    for n in names do
      let some a := env.find? (`AIM397 ++ n) | throwError "missing frozen {n}"
      let some b := env.find? (ns ++ n) | throwError "missing proof {ns ++ n}"
      unless b matches .thmInfo _ do throwError "{n} is not a theorem"
      unless a.levelParams.isEmpty && b.levelParams.isEmpty do throwError "levels {n}"
      unless a.type == b.type do throwError "MISMATCH {n}"
      let axs ← liftCoreM <| collectAxioms (ns ++ n)
      for x in axs do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains x do
          throwError "{n} uses {x}"
      logInfo m!"same statement, axioms {axs}: {n}"
      count := count + 1
  unless count == 19 do throwError "expected 19, got {count}"
  logInfo "ALL 19 FROZEN THEOREMS MATCH"
