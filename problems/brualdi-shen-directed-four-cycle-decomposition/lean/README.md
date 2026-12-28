# Lean verification: part size 8

The standalone project was built successfully on 26 December 2026 using Lean v4.33.1 and the exact Mathlib revision recorded in the lockfile. The 8,714-job build reused a pinned Mathlib dependency cache; the local B307 modules were freshly built. The result is a **formal proof of the partial case**, not a proof of the unrestricted conjecture.

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build B307.SizeEight

The checked theorem is `OMA.S_brualdi_shen_directed_four_cycle_decomposition.sizeEight`. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The finite certificate is checked by the Lean kernel; there is no additional axiom or admitted proof in the theorem. See the exact [build log](build.log). **Out-of-date comments:** `B307/Statement.lean`, `B307/Reduction.lean` and `B307/Finite.lean` still open with "UNCOMPILED DRAFT, NOT A VERIFIED RESULT", written before the build. All three were compiled in the build above. The comments were kept so that the released files match that build byte for byte.

The copied registry definitions in `B307/Statement.lean` are from [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), catalogue statement contributed by @cenyejinxi, under Apache-2.0. The remainder of this AI-assisted formalisation is released under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md). No claim of human peer review or mathematical priority is made.
