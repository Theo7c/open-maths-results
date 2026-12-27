# What is trusted

"Standard" means the axioms `propext`, `Classical.choice` and `Quot.sound`. The full list, one line per theorem, is [AXIOMS.txt](AXIOMS.txt); `check.sh` fails on any difference.

| Theorems | Standard | `native_decide` axioms |
|---|---|---|
| Two-cap inequality: `TStar.tstar_majorant`, `theorem_one`, `theorem_one_majorant`; tests `setting_ball`, `sigma_mass` | yes | none |
| Soundness of the cell check: `cell_bound`, `Cert.sound`, `block`, `Tree.check_of`, `block_of_excl`, `Tree.sound_but`, `Tree.excl_of`, `mkMesh_ok`, `Cert.sound_mesh`, `Tree.excl_of_fine` | yes | none |
| Three single cells: `Cell135.excluded`, `K432.L137.excl`, `K432.L138.excl` | yes | none |
| Cuts and empty cells: `Block<n>.cover`, 26 theorems | yes | none |
| `Join.region_iff`: the five ranges are the union of the 26 boxes | yes | none |
| **`Block<n>.excluded`, 26 theorems** | yes | **one each**, `Block<n>.cells._native.native_decide.ax_1_1` |
| **`Join.excluded`** and its restatement **`Verify.two_cap_exclusion`** | yes | **all 26** |

In total 73 reports: 45 with standard axioms only and 28 that also use `native_decide`.

- **Compiler trust.** Each `native_decide` axiom says that a compiled check returned true. The kernel does not repeat that computation. So the main theorem trusts Lean's compiler, interpreter and runtime, including GMP arithmetic. A fault there could accept a false certificate.
- **Threads.** Blocks 390, 392 and 396 also trust Lean's thread runtime. This does not show in the axiom list.
- **Prebuilt Mathlib.** `check.sh` confirms the commits of Mathlib and its dependencies, but trusts their compiled files. It also trusts the installed Lean binary and records the launcher's hash.
- **Definitions.** Lean cannot check that `Setting` means what the text says. That rests on reading.
- **Not trusted.** The search programs and saved cells in `certificates/`. Lean recomputes every accepted cell.
