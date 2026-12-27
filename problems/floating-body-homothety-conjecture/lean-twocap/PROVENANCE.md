# Provenance

27 December 2026. **AI-written, AI review only. No human mathematician has checked the proof, the statement or the definitions.** Novelty is not established.

## Sources

- 54 Lean files: private research repository, commit `38ef78897588ab9b3b9a16e67e850e38ba19135e`, folders `lean-tstar` (5) and `lean-twocap-cell` (49), copied byte for byte. `COMPILE-ORDER.sha256` lists their hashes.
- `src/Verify.lean`, `check.sh` and the documents were written for this package.
- `certificates/`: same commit, unchanged. `records/check-oracle.out` is from commit `caed4ef`.

## AI disclosure

| Step | By | Limit |
|---|---|---|
| Lean proofs, certificates and generators | Anthropic Claude Opus 5.6 is named in the notes for the two-cap inequality; the cell files' own notes name no version | – |
| Source review of block .436–.440 | not named in the review file | read the lead's log, no Lean rerun |
| Source review of the 23 blocks from .400 up: sound, documentation fixes | recorded as another model family; not named in the review file | no Lean rerun |
| Source review of .390–.400, the fine mesh and the threaded check: sound, documentation fixes | recorded as another model family; not named in the review file | no Lean rerun |
| Source review of the join: sound | recorded by the lead as OpenAI GPT; version not recorded | no Lean rerun |
| Second look at .390–.400, the fine mesh and the join | same model family as the author, so not independent | – |
| Release audit | Claude Opus 5.6, same family | sources only |
| This package and its replay | Claude Opus 5.6, same family | – |

Research coordinated by Theo7c.

## Earlier runs of the same mathematical sources

| Log | Run | Weakness |
|---|---|---|
| `records/check-lead.out`, `records/check-join-lead.out` | lead, all 26 blocks and then the join | does not state machine, versions or commit |
| `records/check-oracle.out` | second machine, everything in one go | same; that it was an aarch64 machine is known only from project notes |

Their 71 axiom reports are identical. They print no report for `Join.excluded`, because the source file pins that list and stops on any difference. `Verify.lean` prints it.

Without Lean, `certificates/lean-twocap-cell/search/audit_tree.js` re-evaluated all 6353 accepted and 1714 empty cells and all passed, by the project's record. It shares the algorithm, not the implementation.

For this package, `dump_block.js` was run on the 26 saved `coarse_*.jsonl` files. Its output equals the 26 block files byte for byte.
