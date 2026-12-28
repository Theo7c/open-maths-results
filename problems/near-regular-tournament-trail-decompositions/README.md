# Almost all near-regular tournaments split into directed trails of any prescribed lengths

**In short:** the limit is 1, with 1 - rho(n) = e^{-Theta(n)}. **This proof leaves the limiting exponential rate undetermined.**

*Work in progress, 28 December 2026. AI-written. Reviewed by AI only: Claude (same family as the author), then GPT Sol. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

No earlier answer to Problem 5.2 was seen in a limited search on 28 December 2026 (see [prior art](PRIOR-ART.md)).

## The published problem

A. Beshirov, I. Damnjanović, Ž. Ranđelović, J. Shaw and Q. Tang, *On the decomposability into trails of tournaments and complete multigraphs*, arXiv 2612.36766v1, Problem 5.2 (numbering worked out from the TeX; the last problem of the Conclusion):

The source text, exactly as in its TeX:

```tex
Determine the asymptotic behavior of $\rho(2k)$ as $k \to \infty$. In particular, find nontrivial lower and upper bounds on $\rho(2k)$, determine whether $\lim_{k \to \infty} \rho(2k)$ exists, and if it does, find its value. Is it true that $\lim_{k \to \infty} \rho(2k) = 1$?
```

In plain text:

> "Determine the asymptotic behavior of rho(2k) as k -> infinity. In particular, find nontrivial lower and upper bounds on rho(2k), determine whether lim_{k -> infinity} rho(2k) exists, and if it does, find its value. Is it true that lim_{k -> infinity} rho(2k) = 1?"

A tournament is near-regular if its out-degrees differ by at most one. For even n it is universally decomposable if, for every list of at least n/2 positive integers summing to the number of arcs, its arcs split into directed trails of exactly those lengths. rho(n) is the proportion of universally decomposable tournaments among near-regular tournaments of order n, up to isomorphism.

## What is claimed (candidate)

There are constants 0 < c < C such that, for all large even n, e^{-Cn} <= 1 - rho(n) <= e^{-cn}. In short, 1 - rho(n) = e^{-Theta(n)}. The constant in that exponent is **not** determined.

| Asked | Answer claimed |
|---|---|
| Asymptotic behaviour | 1 - rho(n) = e^{-Theta(n)}: the order of the exponent, **not its constant** |
| Nontrivial lower and upper bounds | 1 - e^{-cn} <= rho(n) <= 1 - e^{-Cn} for large even n |
| Does the limit exist? | yes |
| Its value; is it 1? | yes, it is 1 |

The same bounds hold for labelled tournaments. The proof also gives a deterministic statement: every large near-regular tournament of even order satisfying some explicit neighbourhood conditions is universally decomposable (Theorem 2 in [proof.md](proof.md)).

## What is not claimed

- **The constant in the exponent is not determined**, nor whether (1/n) log(1 - rho(n)) converges. A strict reader of "asymptotic behavior" might want it. The limit question itself does not need it.
- Anything for small n. The result is purely asymptotic; the threshold is not computed and would be astronomically large. It says nothing about orders 12 and 14 (Problem 5.1 of the source).
- That the result is new.

## Lean target

No Lean proof exists. Target statements, written by hand, **not compiled or type-checked**. They state what a machine proof would have to show; there is no machine proof.

```lean
import Mathlib
open scoped Classical
open Filter Topology

/-- `r x y = true` means there is an arc from `x` to `y`. -/
def IsTournament {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ x, r x x = false) ∧ ∀ x y, x ≠ y → r x y = !(r y x)

def outNbrs {n : ℕ} (r : Fin n → Fin n → Bool) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => r x y = true)

def inNbrs {n : ℕ} (r : Fin n → Fin n → Bool) (y : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => r x y = true)

def NearRegular {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  IsTournament r ∧ ∀ x y, (outNbrs r x).card ≤ (outNbrs r y).card + 1

/-- The arcs used by a walk given as its list of vertices. -/
def arcsOf {n : ℕ} (w : List (Fin n)) : List (Fin n × Fin n) := w.zip w.tail

/-- For even `n`: every list of at least `n/2` positive lengths adding up to the number of
arcs is realised by directed trails that use every arc exactly once. -/
def UniversallyDecomposable {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  ∀ a : List ℕ, n / 2 ≤ a.length → (∀ x ∈ a, 0 < x) → a.sum = n * (n - 1) / 2 →
    ∃ ws : List (List (Fin n)),
      ws.map List.length = a.map (· + 1) ∧
      (∀ w ∈ ws, ∀ p ∈ arcsOf w, r p.1 p.2 = true) ∧
      (ws.flatMap arcsOf).Nodup ∧
      (∀ x y, r x y = true → (x, y) ∈ ws.flatMap arcsOf)

def isoClass {n : ℕ} (r : Fin n → Fin n → Bool) : Set (Fin n → Fin n → Bool) :=
  {s | ∃ e : Equiv.Perm (Fin n), ∀ x y, s (e x) (e y) = r x y}

/-- Proportion up to isomorphism. -/
noncomputable def rho (n : ℕ) : ℝ :=
  ((isoClass '' {r : Fin n → Fin n → Bool | NearRegular r ∧ UniversallyDecomposable r}).ncard : ℝ) /
  ((isoClass '' {r : Fin n → Fin n → Bool | NearRegular r}).ncard : ℝ)

/-- Proportion among labelled tournaments. -/
noncomputable def rhoLabelled (n : ℕ) : ℝ :=
  ({r : Fin n → Fin n → Bool | NearRegular r ∧ UniversallyDecomposable r}.ncard : ℝ) /
  ({r : Fin n → Fin n → Bool | NearRegular r}.ncard : ℝ)

def ExpBounds (f : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n →
    Real.exp (-C * n) ≤ 1 - f n ∧ 1 - f n ≤ Real.exp (-c * n)

/-- Theorem 1. -/
theorem theorem_one : ExpBounds rho ∧ ExpBounds rhoLabelled := by
  sorry

/-- The limit question. -/
theorem limit_rho : Tendsto (fun k => rho (2 * k)) atTop (𝓝 1) := by
  sorry

/-- Condition (Q); `n = 2 * m`, out-degree `m` is the set V+, out-degree `m - 1` is V-. -/
def CondQ (m : ℕ) (r : Fin (2 * m) → Fin (2 * m) → Bool) : Prop :=
  let Vp := Finset.univ.filter (fun x => (outNbrs r x).card = m)
  let Vm := Finset.univ.filter (fun x => (outNbrs r x).card = m - 1)
  (∀ x y, x ≠ y → 24 * (2 * m) ≤ 100 * (outNbrs r x ∩ inNbrs r y).card) ∧
  (∀ x ∈ Vp, 24 * (2 * m) ≤ 100 * (outNbrs r x ∩ Vm).card) ∧
  (∀ y ∈ Vm, 24 * (2 * m) ≤ 100 * (inNbrs r y ∩ Vp).card) ∧
  (∀ x ∈ Vp, ∀ x' ∈ Vp, x ≠ x' →
    36 * (2 * m) ≤ 100 * ((outNbrs r x ∪ outNbrs r x') ∩ Vm).card)

/-- Theorem 2. -/
theorem theorem_two : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ r : Fin (2 * m) → Fin (2 * m) → Bool,
    NearRegular r → CondQ m r → UniversallyDecomposable r := by
  sorry
```

## Files

- [proof.md](proof.md): the statements and proof
- [checks/README.md](checks/README.md): states that no computation was used

## Background and credit

The definitions, the problem and the family of bad tournaments used for the lower bound on 1 - rho(n) (proof of the source's Theorem 1.6) are from the source paper. The proof cites B. D. McKay, *The asymptotic numbers of regular tournaments, Eulerian digraphs and Eulerian oriented graphs*, Combinatorica 10 (1990), 367-377, for the number of regular tournaments, and the standard Gallai-Milgram and Hall theorems and Hoeffding's (Chernoff-type) bound. [Provenance](PROVENANCE.md) records what was read for each.
