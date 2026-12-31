# Lean verification report: queue size in an input-queued switch

**Result.** The full claim of the note is proved in Lean 4.34.1 with Mathlib (commit d13f23b723): the upper bound, the lower bound, and the three exponents equal to 1 for optimal policies. No gap was left and no error was found in the written proof. This is a machine check of a proof written by AI. It is not human peer review, and it says nothing about whether the result is new.

The Lean files were written by Claude Opus 5.6 (Anthropic). Lean source: Apache-2.0. The question and conjecture are due to Shah, Tsitsiklis and Zhong (2011); see the note for the other credits.

## Theorems (`SwitchQ/Main.lean`)

```lean
theorem switch_queue_scaling :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ lam : E n → ℝ, IsRate lam → 0 < load lam → load lam < 1 →
      Qstar lam ≤ ENNReal.ofReal (C * n * (1 + Real.log n) ^ 3 / (1 - load lam))) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ < 1 →
      ENNReal.ofReal (n / (16 * (1 - ρ))) ≤ Qstar (fun _ : E n => ρ / n)) ∧
    IsGLB Exp0 1 ∧ IsGLB Exp1 1 ∧ IsGLB Exp2 1

theorem exponents_eq_one : sInf Exp0 = 1 ∧ sInf Exp1 = 1 ∧ sInf Exp2 = 1

theorem nonvacuous (n : ℕ) (hn : 1 ≤ n) :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ lam : E n → ℝ, IsRate lam ∧ load lam = ρ) ∧
    ∀ lam : E n → ℝ, IsRate lam → 0 < load lam → load lam < 1 →
      ∃ π : Policy n, PosRec lam π ∧ ∃ ν, Stationary lam π ν ∧ meanQ ν < ∞
```

## What the definitions say (`SwitchQ/Defs.lean`, `SwitchQ/Main.lean`)

- **Model.** A state gives the number of waiting packets for each input-output pair. In each slot the policy picks a matching from the state, one packet leaves each nonempty queue in it, and then each pair receives a packet with its own probability, independently. A policy is any function from states to matchings and may depend on the rates.
- **`Qstar`** is the infimum of the stationary mean total queue over positive recurrent policies, infinite if there is none. Positive recurrent means that some state has finite mean return time and is reached with probability one from every state.
- **`load`** is the largest row or column sum of the rates.
- **`Exp0`** is the set of exponents β for which one constant c gives Q* ≤ c n^β/(1−ρ) for all n ≥ 1 and all rates with load ρ in (0,1).
- **`Exp1`** asks for limsup (1−ρ)Q* ≤ c n^β for every n, over rates whose load tends to 1 from below.
- **`Exp2`** asks for limsup Q*/n^β ≤ c/(1−ρ) as n grows, for every fixed ρ and every choice of rates of load ρ, one for each n. The source writes this for "all λ". Since λ changes size with n, this reading as a sequence is ours.

## Tools proved here rather than assumed

Kőnig edge colouring, a cut formula for the largest port-constrained selection (used in place of max-flow min-cut), edge strengths and cut counting, a Bernstein-type deviation bound over all cuts, the halving of selected packets, and the passage from a schedule with memory to a stationary policy.

## Differences from the written proof

- Constants differ. The proof uses C = 2^55 (the note says about 2^45), and several thresholds and margins inside the argument are larger. The form of the bound is the same.
- The lower bound does not compare with a separate single-server queue. It applies a convex test function, quadratic up to a cut-off and linear beyond, directly to one input's queue in the stationary state, and then lets the cut-off grow. The stated bound is unchanged.
- Integer targets come from the same deviation bound applied to one slot with fractional probabilities.
- An extra level 0, with no eligible pairs, starts the hierarchy.
- The schedule must only serve packets that are waiting before the slot's arrivals. The note leaves this implicit; here it is a separate lemma (`mat_le`).

## Not proved

- Anything about the MaxWeight policy.
- The bound n/(1−ρ) without logarithms.
- An explicit policy or a usable constant.

## Checks

- `replay-log.txt` is the output of a clean build of all modules followed by `leanchecker` on each one.
- `#print axioms` on the three theorems gives only `propext`, `Classical.choice` and `Quot.sound`.
- There is no `sorry`, `native_decide`, added axiom or compiler-trusting step.
- The author of the Lean files compared the definitions with the source; GPT 6.2 Sol (OpenAI) did so again on 31 December 2026 against Sections 2 and 3 of the journal text and rebuilt the package. No human has.

To repeat: `RECHECK=1 MATHLIB_PACKAGES=<packages folder of a built Mathlib> ./build.sh`.
