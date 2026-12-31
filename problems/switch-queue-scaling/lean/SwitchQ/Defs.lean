import Mathlib

/-!
# Input-queued switches: definitions

The model of Shah, Tsitsiklis and Zhong (2011), Section 2. In each slot the policy sees the queues,
a matching is served, and then new packets arrive, independently for the different pairs.
-/

open scoped BigOperators ENNReal
open Filter Topology

namespace SwitchQ

/-- Input-output pairs of an `n` by `n` switch. -/
abbrev E (n : ℕ) := Fin n × Fin n

/-- A queue state: the number of waiting packets of each input-output pair. -/
abbrev St (n : ℕ) := E n → ℕ

/-- A set of pairs is a matching if no two of its pairs share an input or an output. -/
def IsMatching {n : ℕ} (M : Finset (E n)) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'

/-- A stationary Markov policy: a matching for each queue state. -/
def Policy (n : ℕ) := {π : St n → Finset (E n) // ∀ x, IsMatching (π x)}

/-- One slot: serve the matching `M` (one packet from each nonempty queue in it), then add one
packet to each queue in the arrival set `A`. This is equation (1) of the source. -/
def next {n : ℕ} (x : St n) (M A : Finset (E n)) : St n :=
  fun e => (x e - if e ∈ M then 1 else 0) + if e ∈ A then 1 else 0

/-- The probability that exactly the pairs in `A` receive a packet in a slot: independent
Bernoulli arrivals with rates `lam`. -/
noncomputable def arr {n : ℕ} (lam : E n → ℝ) (A : Finset (E n)) : ℝ≥0∞ :=
  ∏ e, if e ∈ A then ENNReal.ofReal (lam e) else ENNReal.ofReal (1 - lam e)

/-- The mean of `g` after one slot from `x` when `M` is served. -/
noncomputable def ex {n : ℕ} (lam : E n → ℝ) (x : St n) (M : Finset (E n)) (g : St n → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑ A, arr lam A * g (next x M A)

open Classical in
/-- The transition probability from `x` to `y` under the policy `π`. -/
noncomputable def trans {n : ℕ} (lam : E n → ℝ) (π : Policy n) (x y : St n) : ℝ≥0∞ :=
  ex lam x (π.1 x) (fun w => if w = y then 1 else 0)

/-- `ν` is a stationary distribution of the queue chain under `π`. -/
def Stationary {n : ℕ} (lam : E n → ℝ) (π : Policy n) (ν : St n → ℝ≥0∞) : Prop :=
  ∑' x, ν x = 1 ∧ ∀ y, ∑' x, ν x * trans lam π x y = ν y

open Classical in
/-- `surv lam π z k x`: the probability that the chain started at `x` does not visit `z` at any of
the times `0, ..., k-1`. -/
noncomputable def surv {n : ℕ} (lam : E n → ℝ) (π : Policy n) (z : St n) : ℕ → St n → ℝ≥0∞
  | 0, _ => 1
  | k + 1, x => if x = z then 0 else ex lam x (π.1 x) (surv lam π z k)

/-- The mean time of the first return to `z`, for the chain started at `z`: the sum over `k` of the
probability that `z` is not visited at any of the times `1, ..., k`. -/
noncomputable def returnTime {n : ℕ} (lam : E n → ℝ) (π : Policy n) (z : St n) : ℝ≥0∞ :=
  ∑' k, ex lam z (π.1 z) (surv lam π z k)

/-- Positive recurrence: some state `z` has finite mean return time and is reached with probability
one from every state. (So there is exactly one recurrent class, it is positive recurrent, and the
chain ends up in it from every start.) -/
def PosRec {n : ℕ} (lam : E n → ℝ) (π : Policy n) : Prop :=
  ∃ z, returnTime lam π z < ∞ ∧ ∀ x, Tendsto (fun k => surv lam π z k x) atTop (𝓝 0)

/-- The total number of waiting packets. -/
def tot {n : ℕ} (x : St n) : ℕ := ∑ e, x e

/-- The mean total queue under the distribution `ν`. -/
noncomputable def meanQ {n : ℕ} (ν : St n → ℝ≥0∞) : ℝ≥0∞ := ∑' x, ν x * (tot x : ℝ≥0∞)

/-- `Q*(n, lam)`: the least steady-state mean total queue over all positive recurrent stationary
Markov policies (which may depend on `lam`); infinite if there is none. -/
noncomputable def Qstar {n : ℕ} (lam : E n → ℝ) : ℝ≥0∞ :=
  ⨅ (π : Policy n) (_ : PosRec lam π) (ν : St n → ℝ≥0∞) (_ : Stationary lam π ν), meanQ ν

/-- The load: the largest row or column sum of the rate matrix. -/
noncomputable def load {n : ℕ} (lam : E n → ℝ) : ℝ :=
  ⨆ i : Fin n, max (∑ j, lam (i, j)) (∑ j, lam (j, i))

/-- The entries of `lam` are Bernoulli parameters. -/
def IsRate {n : ℕ} (lam : E n → ℝ) : Prop := ∀ e, 0 ≤ lam e ∧ lam e ≤ 1

end SwitchQ
