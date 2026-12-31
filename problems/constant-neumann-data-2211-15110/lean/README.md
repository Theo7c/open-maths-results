# Lean check: both conjectures, read literally, are false

**Status: complete for the literal disproofs, not for the whole note.** Lean proves that Conjecture 1 fails for a circular sector of angle 32/27,
and that Conjecture 2 fails for a 2 × 1 rectangle, both over `H¹`. The rectangle example follows from the source's own result and is not our finding.
Written by an AI model; GPT 6.2 Sol (OpenAI) compared the two disproved statements with arXiv v2 on 31 December 2026; no human has.

| Lean theorem | Content |
|---|---|
| `not_conjecture1` | Conjecture 1 is false |
| `sector_counterexample` | the sector: `κ₁ = μ₂`, solutions exist, the limit is in [0, 8.3), and `P²/(2A)` > 8.56 |
| `not_conjecture2H` | the literal Conjecture 2 is false |
| `lemma1`, `lemma2`, `lemma3`, `rectangle`, `not_conjecture2` | the earlier partial version, with `C¹` functions |

**Not covered:** the full range of limits in Theorem 1, the Corollary on equality, Theorem 2 (angle 1.19), Theorem 3 (smooth domains) and Theorem 4
(exactly one mirror line).

[REPORT.md](REPORT.md) has the exact statements, the differences from the written proof, credit and how to check it. The recorded run is
[replay-log.txt](replay-log.txt).
