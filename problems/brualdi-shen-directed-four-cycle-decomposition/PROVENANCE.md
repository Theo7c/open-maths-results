# Provenance and verification status: K_{8,n}

25 December 2026.

The argument, text, certificate and original checker (`verify/verify.py`) were produced by Claude, an AI model made by Anthropic, under the research coordination of Theo7c. Gemini, an AI model made by Google, reviewed the argument and wrote the separate checker (`verify/independent_checker_v2.py`) from the written statement. GPT, an AI model made by OpenAI, reviewed the argument separately. AI review is not human peer review.

## What was checked

| Check | By | Result | Limit |
|---|---|---|---|
| Written argument (sections 1 to 3) | Gemini | no error found | AI review |
| Written argument, and logic of the original checker | GPT | no error found, no repair needed | AI review; did not rerun the 960 cases, relied on recorded runs; did not audit the separate checker |
| Structure of the certificate: all 2,268 rows, their row sums, list sizes and the count of 960 cases | GPT, with its own code | as stated in the note | does not test the 960 cases themselves |
| Claim 3 on the certificate, original checker, as supplied here | Claude | 960 of 960 cases, exit code 0 | written and run by the same model family as the proof |
| **Run A.** Claim 3 on the certificate, separate checker, version 1 | program by Gemini, run by Claude | 960 of 960 cases, exit code 0 | reads the author's certificate |
| **Run B.** Lists rebuilt from C_0 alone, separate checker, version 2 | program by Gemini, run by Claude | 960 of 960 cases, exit code 0 | a different version from Run A |
| **Run C.** Both parts in one run (`--mode all`), using the checker and certificate supplied here | program by Gemini, run by Claude | 960 of 960 on the certificate and 960 of 960 on the rebuilt lists, exit code 0 | same program as Run B, so not a further independent check |
| Search for earlier work | Claude | see [PRIOR-ART](PRIOR-ART.md) | not exhaustive |

**Run A** also built 22 example decompositions, with n from 0 to 20, and checked them arc by arc. As a control, allowing only the first list as a target made 288 of 320 cases fail, so the checker can report failure.

**Run B** rebuilt lists of sizes 24, 648 and 1596, the same sizes as the certificate. Each rebuilt list equals the certificate's list up to a symmetry. It also checked 7 example decompositions, with n from 0 to 12, arc by arc.

**Run C** repeated the examples and the control above, with the same results.

The logged run of the original checker, and Runs A, B and C, used Python 3.12.3 on one core, without `-O`. The original checker took 21 seconds, Runs A and B under 25 seconds each, and Run C 44 seconds.

## Limits

- Runs A, B and C use one checker, the separate one, in two versions. Only version 2 is supplied here; Run C covers both parts with it.
- The first attempt at the rebuild, with version 1, stopped with an error. The cause was a fault in the checker, which did not close its working set under all symmetries. Version 2 repairs this. Its opening comment describes the change and mentions version 1, which is not included.
- Gemini has not seen the output of Runs B and C. GPT read a record of Run B, but has not seen Run C.
- No human mathematician has checked the note. The size-8 theorem has since been formally verified; see below. Novelty is unknown.

## Changes from the reviewed draft

The text from the title to the end of section 3 of [proof.md](proof.md) is byte-for-byte the reviewed draft. The status banner is new, and section 4 (how to reproduce) is rewritten for this folder. Section 4 also adds two reading notes suggested in review.

| File | SHA-256 |
|---|---|
| reviewed draft | `faff5ff25d53e63ef2b2880a20c362915390abcf6f820ff5bd6ca0c9b283d491` |
| `certificate_m8.json`, unchanged | `0f3b9ffe493bcdc4fdf90fc52d00c950b35d47b1063ae68e8cc209891697b23b` |
| `verify/verify.py`, original checker, unchanged | `87e609139f4484b04f376f98f680be328d55fd01bed61022fea66bdecbf3419d` |
| `verify/independent_checker_v2.py`, separate checker, unchanged | `91b99239467fa6f90aae7dce38206fe3d6ded43f4e9fe740c2c253878040a0a1` |

Later change (29 December 2026): `verify/verify.py` gained guards that refuse Python's optimised mode and a certificate of the wrong shape. The hash above is the earlier, reviewed version.

## Third-party material

No third-party paper is reproduced. The Lean statement definitions reproduce the Apache-2.0 upstream registry definitions with attribution in the Lean package. Earlier work is cited and summarised in our own words.

## Lean verification (26 December 2026)

The pinned standalone project was compiled from unchanged source in a separate Lake project with cached pinned dependencies. The exact build log records 8,714 jobs, exit 0, and the sole axioms propext, Classical.choice and Quot.sound for the theorem sizeEight. See [the checked source and log](lean/README.md). This checks the size-8 specialization only; no unrestricted conjecture, human review or novelty claim.

## Ten-row note (27 December 2026)

The reduction, search program and checkers were written with AI assistance (Claude models, coordinated by Theo7c). A GPT model reviewed the reduction, case coverage and checker and returned "holds with fix"; the fix (no resume from saved results) is in `ten-rows/check_all_v3.py`. That review did not run the full 259-file check and did not read the final page text. The full check was run separately and passed. No human review, no second independent checker, novelty not established.

Later on 27 December a [Lean formalisation](ten-rows/lean-d8/README.md) was written and built by Claude models. Its proof rules use only the three standard axioms; its final theorems also use `native_decide`. A GPT model reviewed the statements, soundness and this wording before release.

| File | SHA-256 |
|---|---|
| `ten-rows/check_tree_v2.py` | `56a7b0089d9f7c580ec81d2970d3a3b71ceccf616838bd6a57ce553b6f7b7ff2` |
| `ten-rows/check_all_v3.py` | `e083c4f0e571108bc411bfbf62cd43592d66f1be86ccae146e2ab5e36022b6a0` |
| `ten-rows/dfs.rs` | `d92d4ffa40e790c60100d7d4088e1211439ec2021027603cce6c117d1e5b69c4` |
| `ten-rows/certificates.sha256` | `6aa74830138aef5b8ef2535fbdd0cc4cd7f9807794b6a9181ee46c0bbcd306e4` |

Update, 27 December: a second GPT review read the published page and ran the released checker and files (all 259 passed). It asked for wording fixes to `ten-rows.md` only; its replacement text was applied. Theorem, checker and certificates are unchanged.
