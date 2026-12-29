# Provenance of the partial theorem on Protasov's Conjecture 1 (l = 1)

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

28 December 2026. **Status: partial theorem for l = 1; 4 ≤ n < exp(10^13) and every l ≥ 2 not settled; reviewed by AI only; no Lean; novelty unestablished.** AI review is not peer review.

## Steps and reviews

Times are UTC on 28 December 2026. They come from working records that do not agree to the minute, so read them as approximate. "Claude" is Claude Opus 5.6 (Anthropic).

| Step | By | Time | Result | Limit |
|---|---|---|---|---|
| NOTE6 (weights, neighbourhood theorem, torus principle, n = 3 nodes) | Claude | 14:50 | written | certificate not yet written or run |
| NOTE5 (Theorem P, n_0 not computed) | Claude | 14:56 | written | |
| Review of NOTE6 | Claude, a separate read-only run | 15:01 | holds with fixes; fixes applied | same family as the author |
| Review of NOTE5 | Claude, read-only | 15:02 | holds with fixes; fixes applied later (16:28) | same family; those fixes had no separate same-family re-check |
| NOTE7 (explicit n_0 = exp(10^13)) | Claude | 16:32 | written | hand arithmetic |
| Certificate program and CERT-IV | Claude | about 16:15–16:30 | written; tests passed | |
| Review of the certificate program | Claude, read-only | 16:34 | holds; ran nothing | same family; did not review NOTE6 again |
| Certificate runs | — | 16:33 and 16:35 | CERTIFIED both times | one machine, two mpmath releases; see the trust assumption |
| Review of NOTE7 | Claude, read-only | about 16:50 | holds; five cosmetic notes applied | same family; outside books not checked |
| **Final review on the frozen text** (NOTE5, NOTE6, NOTE7, CERT-IV, program) | **GPT Sol** (codex `gpt-6.2-sol`, medium effort), read-only, one run | about 17:30 UTC | **n = 3: HOLDS** under the certificate's stated arithmetic assumptions. **Theorem P: HOLDS WITH FIXES. n_0 = exp(10^13): HOLDS WITH FIXES.** Wording: holds with fixes | did not check mpmath's internals, book editions, novelty, Lean or a smaller n_0 |
| Fixes F1–F4, giving NOTE5b, NOTE7b, CERT-IVb | Claude | 17:37 | applied | |
| Check of F1–F4 | Claude, a fresh read-only run | about 17:40 | all HOLD | same family; unchanged material, Protasov's paper and novelty not checked |
| Wording points W1–W6 | Claude | about 17:43 | applied | wording only; not checked one by one |

**Second GPT Sol check, about 20:59 UTC.** A new read-only run of the same model read the change lists, the amended estimates, the certificate receipts, the README and the Lean statement below, and Section 2 of the paper. F1–F4 hold at the stated scope. It confirmed the example against the paper's Section 2 remark. It asked for two wording changes in the README and one correction of a formula in NOTE7b, section 4 ("xi/gam" should read "xi t/gam"; the next step already used the right form). All were applied and not re-read. It did not rerun the certificate, check mpmath's internals, compile Lean or open the journal editions, and it did not comment on W1–W6 separately.

**Second version of the certificate, without the assumption on mpmath's exp, sin, cos and pi, 29 December 2026.** Claude wrote [CERT-TAYLOR.md](CERT-TAYLOR.md) and [verify/cert_torus_taylor.py](verify/cert_torus_taylor.py), in which those functions are computed with proved error bounds, and ran it twice. GPT Sol (codex `gpt-6.2-sol`, medium effort), read-only, one run on 29 December 2026: mathematics and code HOLD; wording holds with fixes, applied and not re-read. It also asked for a wider sine test, which was added and passed. It repeated the full run with the same result. It did not run the Arb cross-check, inspect mpmath 1.4.1, or re-prove NOTE6 or the large-n theorem. The first program and its runs are unchanged and still rely on the assumption.

## Fixes after the final review

| | Change |
|---|---|
| F1 | NOTE5b, Lemma 3(ii): the edge exponent is −c n min(\|v\|^3, 1)/log n. The earlier n\|v\|^3/log n was false for \|v\| > 1. The bound exp(−c log^5 n) that the proof uses still follows |
| F2 | The short horizontal pieces of the contour are now bounded explicitly (NOTE7b, sections 2.4 and 4) and the same omission is repaired in NOTE5b, section 3. No constant and no n_0 changed |
| F3 | The domain is stated as Protasov's right half-disc, Re z > 0. The closed half-disc is handled by a limiting argument (Corollaries P' and Q') |
| F4 | The certificate status is replaced by the two run receipts, and the 2^-120 allowance on mpmath.iv is labelled a TRUST ASSUMPTION |

The same-family check found F1–F4 all holding. For F2 the checker got its own figures: integrand 4.848e6 N^-1/2, kernel norm 17.725 sqrt(n), 2.74e5/N for both connectors, inside the room of 1.4e7 N^-1/2.

It also raised minor points, applied afterwards as W1–W6:

| | Wording point |
|---|---|
| W1 | "the edge part D_e (defined by Lemma 2 with theta = 1/4)" added to Lemma 3(ii) of NOTE5b |
| W2 | Summary tables of NOTE5b and NOTE7b: "PROVED (unreviewed)" replaced by the actual review status |
| W3 | NOTE7b section 2.4: the V_g bound "holds for every v; needed only for abs v ≤ 32" |
| W4 | A pointer line under the title of NOTE6, marked as added later: the certificate has since been run |
| W5 | CERT-IVb section 4: a table row saying where the machine is recorded |
| W6 | Status lines of NOTE5b, NOTE7b and CERT-IVb: updated to the reviews made so far |

## Edits made for this package

Apart from the formula correction above, no statement, proof step or number in the notes was changed. In the four notes:

- a banner was added at the top, and the status lines were updated after the second GPT Sol check;
- the author line names the model instead of an internal agent label;
- internal version labels were removed or replaced by "the frozen text" or "an earlier draft";
- references to an unpublished file of old and new text now point to this page;
- log file names were changed to `verify/cert_run_1.txt` and `verify/cert_run_2.txt`, or marked "not included";
- backslashes and one space were added so that formulas display correctly;
- machine names were replaced by neutral words, and one parenthesis in NOTE6 section 7 naming an internal role was reworded.

[verify/cert_torus_iv.py](verify/cert_torus_iv.py) is byte-identical to the reviewed program (sha256 `f153b4cfdb15ca2396b43fe53bd71bb48a6f40c62305d95f47de89316d2683d9`). `verify/cert_run_1.txt` is unchanged. `verify/cert_run_2.txt` is an excerpt of a longer log with directory paths and one state-file name shortened. Nothing was run for this page. The working repository is not published.

Later change (29 December 2026): both certificate programs now refuse to run with assertions disabled, so the statement above describes `cert_torus_iv.py` before that guard. See [verify](verify/README.md).

## What it depends on

Cited, not re-proved: Protasov's Theorem 2 (the real case); the Harish-Chandra–Itzykson–Zuber formula; the Laguerre bound, NIST DLMF (18.14.8); the Kusmin–Landau inequality (Graham–Kolesnik, Theorem 2.1, book not opened); Phragmén–Lindelöf and the two-constants theorem (Ransford, book not opened); IEEE double arithmetic, numpy's elementary operations, mpmath's basic interval arithmetic. The first certificate also needs the trust assumption above; the second does not. NOTE5b section 10 says which further tools are proved there.

## Lean target

**Statement only, not compiled.** No Lean proof exists. This is the l = 1 claim for n ≥ exp(10^13) as proved in NOTE7b, with m_{1,n} and M_{1,n} as in Definition 1.

```lean
import Mathlib

open scoped Classical

namespace Protasov

variable {n : ℕ}

/-- Multiplicity of the k-th exponent. -/
noncomputable def mult {α : Type*} (h : Fin n → α) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun i => h i = h k).card

/-- P_h: complex span of t^j e^{-h_k t}, j < multiplicity of h_k. -/
noncomputable def P (h : Fin n → ℂ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ (k : Fin n) (j : ℕ), j < mult h k ∧
    f = fun t : ℝ => (t : ℂ) ^ j * Complex.exp (-(h k) * (t : ℂ))}

/-- RP_h for real exponents: real span of t^j e^{-h_k t}. -/
noncomputable def RP (h : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ (k : Fin n) (j : ℕ), j < mult h k ∧
    f = fun t : ℝ => t ^ j * Real.exp (-(h k) * t)}

/-- Values |p'(s)|, s ≥ 0, over p in P_h with sup norm at most 1 on [0, ∞). -/
def valsC (h : Fin n → ℂ) : Set ℝ :=
  {x | ∃ p ∈ P h, (∀ t : ℝ, 0 ≤ t → ‖p t‖ ≤ 1) ∧ ∃ s : ℝ, 0 ≤ s ∧ x = ‖deriv p s‖}

def valsR (h : Fin n → ℝ) : Set ℝ :=
  {x | ∃ p ∈ RP h, (∀ t : ℝ, 0 ≤ t → |p t| ≤ 1) ∧ ∃ s : ℝ, 0 ≤ s ∧ x = |deriv p s|}

noncomputable def M1 (h : Fin n → ℂ) : ℝ := sSup (valsC h)
noncomputable def m1 (h : Fin n → ℝ) : ℝ := sSup (valsR h)

/-- D^n, with D the right half of the closed unit disc without the imaginary axis. -/
def Dn (n : ℕ) : Set (Fin n → ℂ) := {h | ∀ k, ‖h k‖ ≤ 1 ∧ 0 < (h k).re}
def In (n : ℕ) : Set (Fin n → ℝ) := {h | ∀ k, 0 < h k ∧ h k ≤ 1}

noncomputable def M1n (n : ℕ) : ℝ := sSup (M1 '' Dn n)
noncomputable def m1n (n : ℕ) : ℝ := sSup (m1 '' In n)

theorem protasov_conjecture_one_l_one_large (n : ℕ)
    (hn : Real.exp ((10 : ℝ) ^ 13) ≤ (n : ℝ)) :
    (∀ h ∈ Dn n, BddAbove (valsC h)) ∧
    M1n n = m1n n ∧
    M1 (fun _ : Fin n => (1 : ℂ)) = m1n n ∧
    ∀ h ∈ Dn n, h ≠ (fun _ => 1) → M1 h < m1n n := by
  sorry

end Protasov
```

The `BddAbove` clause is there because `sSup` of an unbounded set of reals is 0 in Mathlib, which would otherwise weaken the statement.

## Third-party material

The source's Definition 1 and Conjecture 1 are quoted in [README.md](README.md). No other third-party text is reproduced.
