import WidomJulia.Example

/-! The two sentences of the public claim, as one theorem.

* `julia P` is the boundary of the set of points with bounded orbit under `P` (`Defs`);
* `logCap` is the usual logarithmic capacity, from the energy `∬ log (1/|z - w|) dμ dμ` (`Defs`);
* `widom n E` is the least sup norm on `E` of a monic polynomial of degree `n`, over `logCap E ^ n`;
* `postcrit P` is the union of the forward orbits of the critical values, and `P` is hyperbolic when
  the closure of `postcrit P` does not meet `julia P`. -/

open Set Filter Topology Polynomial

namespace WidomJulia

/-- **The whole claim.** (1) For `0 < |c| ≤ 0.096` the Julia set of `z² + c` is a Jordan curve and
its Widom factors are at least `1 + ε` for one `ε > 0` and all `n ≥ 1`. (2) A connected Julia set of
a hyperbolic polynomial of degree at least two that is not a circle has `inf_{n ≥ 1} W_n > 1`. -/
theorem claim :
    (∀ c : ℂ, 0 < ‖c‖ → ‖c‖ ≤ 0.096 →
      (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = julia (X ^ 2 + C c)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (1 + ε) ≤ widom n (julia (X ^ 2 + C c))) ∧
    (∀ P : ℂ[X], 2 ≤ P.natDegree → Disjoint (closure (postcrit P)) (julia P) →
      IsConnected (julia P) → (∀ (a : ℂ) (r : ℝ), julia P ≠ Metric.sphere a r) →
      1 < ⨅ (n : ℕ) (_ : 1 ≤ n), widom n (julia P)) :=
  ⟨fun _ h0 h1 => ⟨(quadratic_c h0 h1).1, (quadratic_c h0 h1).2.2⟩,
    fun _ hd hyp hJ hne => hyperbolic_inf hd hyp hJ hne⟩

/-- The published question asks for `liminf W_n > 1`; these curves have it. -/
theorem liminf_quadratic {c : ℂ} (h0 : 0 < ‖c‖) (h1 : ‖c‖ ≤ 0.096) :
    1 < liminf (fun n => widom n (julia (X ^ 2 + C c))) atTop := by
  obtain ⟨-, -, ε, hε, h⟩ := quadratic_c h0 h1
  have h2 : (1 : ENNReal) < ENNReal.ofReal (1 + ε) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  exact h2.trans_le (le_liminf_of_le (by isBoundedDefault)
    (eventually_atTop.2 ⟨1, fun n hn => h n hn⟩))

/-- The second part is not empty: `z² + c` meets all its hypotheses for `0 < |c| ≤ 0.096`. -/
example : ∃ P : ℂ[X], 2 ≤ P.natDegree ∧ Disjoint (closure (postcrit P)) (julia P) ∧
    IsConnected (julia P) ∧ ∀ (a : ℂ) (r : ℝ), julia P ≠ Metric.sphere a r :=
  ⟨quad 0.05, hyperbolic_example (by norm_num) (by norm_num)⟩

end WidomJulia

#print axioms WidomJulia.claim
#print axioms WidomJulia.liminf_quadratic
