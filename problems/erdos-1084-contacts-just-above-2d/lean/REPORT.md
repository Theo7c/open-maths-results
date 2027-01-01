# Lean record

Lean 4.34.1, Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. All modules are project files or Mathlib.

## What is checked

| Statement | Where | Meaning |
| :-- | :-- | :-- |
| A | `auditA` in [TA/AuditA.lean](TA/AuditA.lean), proof in [TA/TheoremA.lean](TA/TheoremA.lean) | the maximum is attained and equals U or U−j by the odd-square test; every maximiser contains exactly one set congruent to the cross-polytope |
| B | `theoremB` and `theoremB_cross_polytope` in [CONTACT/Section5.lean](CONTACT/Section5.lean), restated in part by [CONTACT/AuditB.lean](CONTACT/AuditB.lean) | sphere, count of points off it, orthogonal opposite pairs, degree description; cross-polytope below the (j+2)(d−1) cut-off. Uniqueness among all competing cross-polytopes is `TA.unique_cross` |
| C | `auditC` in [TA/AuditC.lean](TA/AuditC.lean), proof in [TA/TheoremC.lean](TA/TheoremC.lean) | for every s = 2^e ≥ 16 a separated point set with at least the stated surplus over U |

**Not in Lean:** the remark that no range j ≤ g(d) with g(d)/√d → ∞ can work, and the prior-work discussion.

No `sorry`, added axiom or `native_decide`. The axiom reports printed for the main results are `propext`, `Classical.choice` and `Quot.sound`, the three standard ones.

Some comments at the top of the source files describe the state when each file was written (for example "PARTIAL" in Section 3, before Sections 2 and 5 existed). The sources are kept exactly as reviewed; this page gives the present state.

## Build

With a built Mathlib at the commit above:

```
MATHLIB_PACKAGES=<its packages folder> RECHECK=1 bash build.sh
```

This compiles the 16 modules in [modules.txt](modules.txt) in order and replays each in the Lean kernel with `leanchecker`. The [result lines of the release run](../records/publisher-check.txt) are saved. The replay uses the same Lean installation, so it is not an independent checker.
