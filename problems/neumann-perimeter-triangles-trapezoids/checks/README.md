# Checks

Section numbers refer to [proof.md](../proof.md). The shape is described by three parameters (g, al, be), section 1. The runs below are from 28 December 2026; all four programs were run again on 29 December on another computer, with the same results.

## What certifies what

| Program | What a passing run certifies | Arithmetic | Recorded result |
|---|---|---|---|
| `trap_cert_exact.py` | Part II, given sections 2, 4 and 5 of proof.md: the strict bound on every cell of the box Q = [0,1]×[0,4]×[0.092,2.7] except those inside regions A and B, and that the cells fill Q | acceptance in exact integers and fractions; floating point (through `trap_cert.py`) only proposes trial functions, directions and margins | [exit 0](logs/cell-run.txt): 626 cells by the diameter bound, 1707 by the 3×3 test, 31 excluded, 681 halvings; smallest proved margin 2.692e-4 |
| `trap_local_exact.py` | Part III, given section 6 of proof.md: the bound on region A (near the 2:1 rectangle with long sides as bases), equality only there. Its exclusion probes test only that the program above excludes the equality cell A and does not exclude four slightly larger cells (one side moved outward each time). That its exclusion rule matches region A in general comes from reading `trap_cert_exact.py` lines 39-43, not from the probes | exact | [PASS, exit 0](logs/long-side-box-run.txt) |
| `trap_thm6_check.py` | 89 numbered constants and inequalities used by hand in sections 2, 3 and 7. **It does not check the argument joining them** | fractions | [89 of 89 OK, exit 0](logs/constants-run.txt) |
| `indep_compact_check.py` | Part II again, with its own cell test (it relies on the argument in its docstring and on Lemma K). A cross-check only; the proof does not use it. Written by the same model family | exact acceptance | [exit 0](logs/second-program-run.txt) |

Parts I and IV (sections 3 and 7) and Lemma K are proofs by hand. The statements by hand that no program checks are listed at the end of section 8.

The cell run used a Python 3.14 with numpy 2.5.5 and scipy 1.18.1. The first and second programs in the table, and the fourth, need numpy; the first two also need scipy (the second imports the first). The third needs only the standard library (it reuses functions from the second).

## Running

From this folder, without `-O`:

```
python trap_cert_exact.py run NEWSTATE 600
python trap_local_exact.py
python trap_thm6_check.py
python indep_compact_check.py run
```

`NEWSTATE` is a new file name for the resumable state (a Python pickle: only load state files you made yourself).

On 29 December 2026 all four programs were run again in full from a copy of this folder (Python 3.12.5, numpy 2.3.5, scipy 1.17.0): exit 0, with the same cell counts and smallest margin for `trap_cert_exact.py`. Since those runs, `trap_cert_exact.py` has gained a guard against disabled assertions. Start with a new state file because the code hash changed. Some original comments are out of date. See section 8 of proof.md.
