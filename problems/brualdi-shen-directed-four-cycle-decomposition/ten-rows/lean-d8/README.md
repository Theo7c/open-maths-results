# The ten-row result in Lean 4

**Read this first: what is trusted.** This is not a purely kernel-checked proof. The final theorems evaluate the certificates with `native_decide`, which trusts Lean's compiler and interpreter (one extra axiom per evaluated theorem, 678 in all). AI-written; AI review only; no human check.

## Theorems

- `D8.D8_holds : StatementD8` - the eight-row statement D(8), for every width.
- `D8.sizeTen : SizeTen` - for every n > 0, every Eulerian orientation of K_{10,n} has a directed 4-cycle decomposition. For odd n there is no Eulerian orientation, so those cases are vacuous.

The statements are in [Statement.lean](Statement.lean). Its digraph definitions are those of the [K_{8,n} package](../../lean/README.md), which reproduces the Apache-2.0 definitions of the upstream problem registry. The registered problem asks for all m and n; this is the case m = 10 only and does not settle it.

## Axioms

| Theorem | Axioms |
|---|---|
| `D8.core_of_checkAll`, `D8.statementD8_of_checkAll`, `sizeTen_of_D8` (a passing check implies the statements) | `propext`, `Classical.choice`, `Quot.sound` |
| `D8.D8_holds`, `D8.sizeTen` (no hypotheses) | the same three, plus 678 `native_decide` axioms |

There is no `sorry` and no hand-written axiom. The Lean checker validates the parsed proof data needed for the theorem. Correctness does not depend on the search program, Python checker or converter producing the intended certificate.

## Reproduce

Needs Lean 4.34.1 (through `elan`), Python 3, about 4 GB of memory, 2 GB of working space in addition to Lean and Mathlib, and the certificates from the [ten-row note](../../ten-rows.md#reproduce), unpacked into `ten-rows/certs` and checked against `certificates.sha256`. Run here:

    lake exe cache get
    D8_OUT="$(mktemp -d "$HOME/d8-lean.XXXXXXXX")" sh check.sh full

The build was tested with existing pinned dependencies. Fresh cache installation has not been tested. One compile runs at a time; it took about 40 minutes on the machine used. Set `D8_CERTS`, `D8_PACKAGES` or `D8_OUT` to use other folders. The last step writes `final.txt` in the output folder (the fresh `D8_OUT`); compare it with [final-axioms.txt](final-axioms.txt).

## Credit

Coordinated by Theo7c; Lean code written and run by Claude models, reviewed by a GPT model. Apache 2.0.
