# PLATE scoped re-check of 0ca610c (Codex gpt-6.2-sol, low, 29 December 2026): HOLDS WITH FIXES

Saved from the reviewer's reply (trimmed); the findings were not rechecked by the person saving them. 0ca610c is a commit of the private working history.

1. Union repair verified (roundAB-notes.md:14-20, 41-68): A over N ∪ w0; Δz=0 a.e. on {z=0} gives u=0 there, so ||g||^2 = 1-A exactly. Tail gain, projection constants, C0-1 in the mean bound, closing cancellation and positive-part gradient bound rederived; AF, AK, AN, AS, corner agree incl. as-lib.py:210-256, corner-arb2.py:69-119. Keep L; keep ||g||^2 = 1-Y^2 with its explanation at line 71.
2. roundAF-notes.md:9-14: AF still asserts pointwise boundary values where Theorem D allows no zero limit at polar points. Keep Φ and the interior differential inequality; remove the pointwise boundary assertions; use Theorem D(2)-(3) for K w_- <= δ/2 and Φ >= -G_Ω(2 w_- δ) >= -G_Ω(δ^2)/K. Inequality (3) unchanged.
3. roundAK-notes.md:12: state <g,u*>^2 >= 1-A-C0 l^2, or a positive part inside the square root.
4. README.md:62 and review-status lines: the union repair differs from the proposed fix for finding 1; the gradient repair follows the proposal. Replace "no review" statements with this scoped re-check and its limits.

Previous first-root, ak-close.py and PLATE-only wording fixes done. 152 checksums pass; no program or log changed. Not done: certificate sweeps, first-root checks, numerical enclosures, cited theorems, rest of proof, novelty.
