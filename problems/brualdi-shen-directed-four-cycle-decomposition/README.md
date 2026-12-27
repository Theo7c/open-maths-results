# Directed 4-cycles in Eulerian orientations of K_{8,n}

**Status:** Partial theorem verified in Lean: one part of size exactly 8, every even n. The full Brualdi-Shen conjecture (all m and n) is not proved here.

**Claim.** For every even n, the arcs of every Eulerian orientation of K_{8,n} can be partitioned into directed 4-cycles. (For odd n there is no Eulerian orientation.)

| Field | Status |
|---|---|
| Catalogue | [Left to Solve: brualdi-shen-directed-four-cycle-decomposition](https://lefttosolve.com/p/brualdi-shen-directed-four-cycle-decomposition) |
| Relation to the entry | **Partial case only.** The entry asks for every m and n, so this could not be submitted as a solution of it |
| Paper proof | [WIP note](proof.md) |
| Computer part | 960 finite cases, checked exactly. Supplied: the [original checker](verify/verify.py), a [separate checker](verify/independent_checker_v2.py) and the [certificate](certificate_m8.json) |
| Review | Two AI reviews, from two model families other than the author's: no error found in the written argument. Neither review reran the 960 cases; see [PROVENANCE](PROVENANCE.md) |
| Human peer review | Not done |
| Novelty | Unestablished; see [prior art](PRIOR-ART.md) |
| Lean formalisation | [Verified, standalone Lean package and build log](lean/README.md); only the size-8 case |
| Upstream proof PR | None |

**Part size 10 (27 December 2026).** A separate [ten-row note](ten-rows.md) states the result for every even n. It is computer-assisted and reviewed by AI only. It has a [Lean formalisation](ten-rows/lean-d8/README.md) that trusts Lean's compiler (`native_decide`), so it is not purely kernel-checked.

## Run the check

Python 3, standard library only. From this folder:

    python verify/verify.py
    python verify/independent_checker_v2.py --mode all

- `verify.py` is the **original** checker, by the author of the proof. Success prints `transitions verified 960`, with exit code 0. Give it no arguments.
- `independent_checker_v2.py` is a **separate** checker, written by a different AI model from the written statement. Success ends with `"status": "PASS"` and exit code 0.

Use normal Python, without `-O` and with `PYTHONOPTIMIZE` unset: `-O` switches off the checks in `verify.py`. More detail is in [section 4 of the note](proof.md); what was actually run, and its limits, is in [PROVENANCE](PROVENANCE.md).

## Reuse

Research coordinated by **Theo7c**. Text: CC BY 4.0. Checker source: Apache 2.0. Third-party work is cited, not relicensed. Reports of a gap, a counterexample or earlier literature are welcome.
