# Formal verification of the fixed-distance lower bound

**Clean build and kernel replay passed on 31 December 2026.** Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, with prebuilt Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. See the [transcript](../records/replay.txt) and [source hashes](../records/sources.sha256).

## Exact statements

[Audit.lean](Sharp/Audit.lean) spells out both sets being counted, so the lower bound can be read without relying on any local definitions. The proofs are in [Main.lean](Sharp/Main.lean).

| Declaration | Content |
| --- | --- |
| `Sharp.polynomial` | $n^4\le180^4k^7m^3$ over the natural numbers |
| `Sharp.main`, `Sharp.Audit.explicit_bound` | $m\ge n^{4/3}/(180^{4/3}k^{7/3})$ with real powers |
| `Sharp.fixed_distances`, `Sharp.Audit.conjecture_1_3` | For each $k\ge1$ there is a positive constant chosen before the space and metric. It works for every $n\ge2$. |
| `Sharp.threshold` | $m\ge n$ at and above $180^4 k^7$ points, with strict inequality above the threshold |
| `Sharp.Audit.examples` | For every $n>k\ge1$ a metric with $n$ points and exactly $k$ positive distances exists, by `CCExt.nonvacuous`. |

Here $V$ is any type with `MetricSpace` and `Fintype` instances, and $n$ is `Fintype.card V`. Distances come from distinct pairs in $V$, so they are positive reals. A line consists of its two distinct generators and all points satisfying one of the three triangle equalities. The count $m$ is the cardinality of a set of subsets of $V$, so it counts coincident lines once. Both the distance set and the family of lines are finite as images of subsets of $V\times V$. There is no assumption of integral distances, a graph realization, bounded aspect ratio, or absence of a universal line.

## How the proof is organized

The [written argument](../PROOF.md) puts $r=(km)^{1/4}$. All intermediate line comparisons take place in the original space.

| Step | Checked implementation |
| --- | --- |
| Matching bound on a set of diameter at most $2d$ | [Basic](Sharp/Basic.lean), `Budget.matching` and `same_cover` use `CCExt.cor4` and `CCExt.exists_cover` with the diameter hypothesis. |
| Intermediate lengths | [Weight](Sharp/Weight.lean), `weighted` and `good_count` yield the weighted sum and a loss at most $2r^3$. |
| Short neighbours | [Cross](Sharp/Cross.lean) and [Short](Sharp/Short.lean) prove the cross-distance and witness rules, then `positive_count` bounds this part by $24r^3$. |
| No short neighbours | [Fork](Sharp/Fork.lean) and [Aspect](Sharp/Aspect.lean) prove `sparse_diameter`, `sparse_rare`, `final_aspect` and `aspect_count`. The three bounds sum to $(13+2+85)r^3$. |
| Combination | [Local](Sharp/Local.lean), `local_bound` rounds $126r^3$ up to $128r^3$. The lemma `ends_bound` applies it to endpoints at distance $2d$. |
| Successive distances | [Descent](Sharp/Descent.lean), `trim`, `common_point` and `descend` give $(176\lvert D\rvert+4)r^3$ for distance set $D$. |
| Conclusion | [Main](Sharp/Main.lean), `scaled_bound` also handles $k>m$ by counting equilateral groups. The final step takes the fourth power and then the real cube root. |

A few counting conventions differ harmlessly. Lean can declare a star using all generators in the local set, and can count both orientations in a tie. It bounds this larger directed collection directly. It allows any qualifying fork instead of fixing one, since the excluded neighbours still form a set of size at most one. Descent records a remaining distance for each distinct pair. Taking the maximum remaining distance gives the written diameter invariant.

## What was checked

The [build script](build.sh) compiled the ten Sharp modules and the five local CCExt dependencies in order into an empty directory. The latter are [Statement](../../chen-chvatal-bounded-distances-exponent/lean/CCExt/Statement.lean), [NonVacuous](../../chen-chvatal-bounded-distances-exponent/lean/CCExt/NonVacuous.lean), [Relations](../../chen-chvatal-bounded-distances-exponent/lean/CCExt/Relations.lean), [Matching](../../chen-chvatal-bounded-distances-exponent/lean/CCExt/Matching.lean) and [Counting](../../chen-chvatal-bounded-distances-exponent/lean/CCExt/Counting.lean) at repository commit `21adb573d9d82803986a39c623d52495d0f5291e`. These supply definitions, proved lemmas and examples. The earlier asymptotic theorem is unused.

All 15 modules then passed `leanchecker -v`, each with an explicit module name. Each of the seven transitive axiom reports listed exactly `propext`, `Classical.choice` and `Quot.sound`. There were 19 linter and deprecation warnings in the five older modules taken together and none in Sharp. The replay used the installed Lean kernel and prebuilt library dependencies. It did not independently rebuild or recheck Mathlib. The formal result is the lower bound and its stated consequences. The known upper construction in the paper and the literature search are outside that check.

The transcript includes a header and timestamps added by the runner. It removes the local checkout prefix from file paths. I compared the entire intervening text with the original build output after that substitution.

[Python diagnostics](../check.py) also test local counting and incidence rules. The [output](../records/check.txt) includes 6,119 cases, with exhaustive integer metrics up to relabelling at four points with lengths 1 through 6 and five points with lengths 1 through 4, plus structured and seeded cases. Their role is to catch mistakes in small configurations.

## Reproduction

From the parent problem folder, set `MATHLIB_PACKAGES` to the absolute path of a built package directory containing Mathlib and its sibling dependencies at the versions above. The script defaults to the standard Linux elan location for Lean 4.34.1. Set `LEAN_TOOLCHAIN_DIR` for another installation of that version. A clean run uses a new output directory.

~~~bash
sha256sum -c records/sources.sha256
mkdir -p lean/.lake
export BUILD_DIR="$(mktemp -d "$PWD/lean/.lake/replay.XXXXXXXX")"
RECHECK=1 bash lean/build.sh
python3 check.py
~~~

The recorded replay used one CPU and one Lean thread. Give `leanchecker` a named module even for a quick check. Running it with just a help flag on this installation started a broader job, which was stopped before the recorded run.
