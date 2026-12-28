# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Date and text | Result and limits |
|---|---|---|---|
| Proof and check program | Claude Opus 5.6 (Anthropic) | 28 December 2026 | candidate proof |
| First review | Claude Opus 5.6 (Anthropic), separate read-only run, medium effort; same family as the writer | 28 December 2026; the reviewed proof text identified below | sound, no gap found. Not checked: journal version of the source, unread 2025-26 papers, the check program |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), medium effort; different family | 28 December 2026; the reviewed proof text identified below | PASS, no mathematical gap found; statement matches Q3 in arXiv version 2; all cases of part 3 checked; program run once, passed. Not checked: journal wording of Q3; several recent papers seen as previews only |
| Search for earlier work | Claude Opus 5.6, three rounds and a short repeat for this note; the final reviewer also looked | 28 December 2026 | see [prior art](PRIOR-ART.md); public sources only |
| Comment fix and this note | Claude Opus 5.6 | 28 December 2026, after the final review | **not reviewed by another model** |

**Reviewed text.** Both reviewers read the same proof file on 28 December 2026. This is AI review, not peer review. SHA-256 of the files as reviewed (UTF-8, line feeds):

- proof: `d95ee29e1d0712ea1eb44893a3338fb883e99b999020cadc4257bf659d653d58`
- `check.py`: `d34ec654ee1bbfe609e7b0771e56cc14b610949dec4437b4358b8003f86ccdb5`

**Edits after the final review.** No claim, hypothesis, proof step or line of code changed.

1. `check.py`, comment at the top only: the final reviewer's optional point. It now treats parts 1 and 2 separately: part 1 uses odd and even witnesses and loses nothing by truncation; in part 2 truncation can lose only representations of even numbers, while the witnesses are odd. A program comparison confirmed that the code below the comment is identical to the reviewed file.
2. `proof.md`, status lines at the top reworded.
3. `proof.md`, section "Credit for parts 1 and 2" added at the end.
4. README.md, PROVENANCE.md, PRIOR-ART.md and SHA256SUMS were written for this note. PRIOR-ART.md was later extended with the GitHub code search result and the list of opened hits (unrelated hits are given as a count only); PROVENANCE.md with this list, the checksums above and the Lean target below.

**Comparison of proof.md with the reviewed proof, by program (28 December 2026).** The reviewed proof differs from the proof.md here only in the status lines at the top and the added credit section at the end. SHA-256 of the reviewed proof: `d95ee29e1d0712ea1eb44893a3338fb883e99b999020cadc4257bf659d653d58`. SHA-256 of proof.md here: `bf8681df73635085cbf730a6b21b722c697d1f89091fad6d9010c5e7f3c39593`. Precisely:

1. the two status lines at the top (lines 3 and 4) were replaced by four (lines 3 to 6);
2. seven lines were added at the end: a blank line and the section "Credit for parts 1 and 2".

To rebuild the reviewed file and check its SHA-256, delete those last seven lines of proof.md and replace lines 3 to 6 by:

```text
Scope label: candidate (claims a full resolution, answer YES, of the last co-minimal question in Section 6 of
Burcroff-Luntzlara, arXiv:2006.12481v2). Not yet independently reviewed.
```

Everything between them (conventions, Theorem, all three proofs, remarks) is identical line for line.

**Checks.** `check.py` was run once after the comment fix, on 28 December 2026 (17:38 UTC, Windows, Python 3.12.5): passed, exit code 0, output in `checks/check.out.txt`. The copy here is byte-identical to the one that was run. Part 3 is not tested by any program.

**Checksums.** SHA256SUMS lists every file of this folder except itself. All checksums here and there are SHA-256 of the UTF-8 file with LF line endings (no carriage returns). A copy saved with Windows CRLF line endings gives different values; convert it to LF first.

**Relies on.** Nothing cited: all three parts are proved in proof.md from the definitions.

**Lean: target only, nothing compiled, no Lean proof.** Nothing in this note is formalised. The statement below was written by hand for Lean 4 with Mathlib and has not been run through Lean, so even its syntax is unchecked. It contains no proof and states targets as propositions.

```lean
import Mathlib

open scoped Pointwise

namespace MinComp

/-- `C` is a minimal additive complement to `W` in the integers: `C + W = ℤ`, and no
proper subset of `C` is a complement to `W` (Burcroff-Luntzlara, arXiv:2006.12481v2). -/
def IsMinimalComplement (C W : Set ℤ) : Prop :=
  C + W = Set.univ ∧ ∀ C' : Set ℤ, C' ⊂ C → C' + W ≠ Set.univ

/-- `(A, B)` is a co-minimal pair: each set is a minimal additive complement to the other. -/
def IsCoMinimalPair (A B : Set ℤ) : Prop :=
  IsMinimalComplement A B ∧ IsMinimalComplement B A

/-- `C = {0, 2, 4, ...} ∪ {-1, -5, -9, ...}`. -/
def C : Set ℤ :=
  {z | ∃ n : ℕ, z = 2 * (n : ℤ)} ∪ {z | ∃ n : ℕ, z = -1 - 4 * (n : ℤ)}

/-- Main target, part 3 of the Theorem: `C` is in no co-minimal pair. -/
def Part3 : Prop := ¬ ∃ W : Set ℤ, IsCoMinimalPair C W

/-- Q3 as asked: some set of integers has a minimal complement and arises as one, but is in
no co-minimal pair. Follows from parts 1, 2 and 3 with `S = C`. -/
def Q3 : Prop :=
  ∃ S : Set ℤ, (∃ D : Set ℤ, IsMinimalComplement D S) ∧
    (∃ W : Set ℤ, IsMinimalComplement S W) ∧ ¬ ∃ W : Set ℤ, IsCoMinimalPair S W

end MinComp
```

A formal proof would have to prove `Part3` and `Q3` exactly as stated. `W` ranges over all sets of integers, finite or infinite, as in the source.
