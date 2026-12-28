# Lean verification: Ritz-value sine bound, k = 3

**Which spread.** Lean uses the spread of the whole matrix A, as the catalogue statement does. Knyazev and Argentati state the conjecture with the sharper spread of A compressed to X + Y. The two forms are equivalent when taken over all data, by a [written argument](../one-sign-change.md) that is not checked in Lean.

This standalone project was rebuilt in a clean folder, by the same AI workflow, on 26 December 2026 using Lean v4.33.1 and the pinned Mathlib lockfile. The 8,707-job build reused pinned dependency artifacts and freshly built the local proof. The theorem OMA.S_g_knyazev_argentati_sine.K3.registryK3_proved, and the exact-registry comparison registry_main_at_three, hold for every ambient dimension and every m <= 3 with the subspace dimension fixed at k = 3. Both the proof and the comparison use only propext, Classical.choice, and Quot.sound, not sorryAx.

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build RitzK3Solution
    lake env lean Verify.lean

The exact [build log](build.log) records the successful build, the type of the specialized registry theorem, and axiom checks. Verify.lean reproduces the registry statement in a separate namespace (including its original open-problem placeholder), checks that the definitions agree by reflexivity, and proves its k = 3 specialization without depending on that placeholder. Its body matches the upstream registry byte for byte except for the namespace. The original statement was contributed by [@nlhoahiep](https://github.com/lefttosolve2/open-math-agents/pull/355543) in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/g-knyazev-argentati-sine.lean), Apache-2.0. The remaining AI-assisted code is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).

**Out-of-date comments:** two comments inside `RitzK3Solution.lean` still say "Uncompiled proof draft" and "NOT A VERIFIED RESULT", written before the build. The whole file was compiled in the build above. The proof source preserves these original draft comments so the bytes match the checked build; the final theorem covers all m <= 3, not only m = 3 as one historical comment says. This is a **partial result**: the registry asks for every k. It is not human peer review, an outside party's rebuild, a claim of novelty, or an upstream submission.
