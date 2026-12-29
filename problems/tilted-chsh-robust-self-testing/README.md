# Robust self-testing from tilted CHSH inequalities (computer-assisted)

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The operator inequality is [Lean-verified](lean/README.md); the step from it to the conjecture is not. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

T. Coopmans, J. Kaniewski and C. Schaffner, *Robust self-testing of two-qubit states*, [arXiv:1902.00870v4](https://arxiv.org/abs/1902.00870) (Phys. Rev. A 99, 052123 (2019)), Conjecture 1: for α ∈ [0,2) a state that achieves tilted CHSH violation β_α has extractability at least s_α β_α + μ_α, with explicit constants s_α and μ_α. The authors report that the operator inequality behind it "turns out to be much harder and we were not able to do it analytically".

## What is claimed

The operator inequality holds for all α ∈ [0,2) and all angles, by exact algebra plus an interval-arithmetic computation. It is also [proved in Lean](lean/README.md), with a different computation. With the paper's own reduction this gives Conjecture 1.

## What is not claimed

Lean proves the operator inequality, not the whole conjecture. The step from the operator inequality to the conjecture is the paper's (Section III) and is cited, not re-proved. The written proof relies on the supplied programs and on the interval library; the Lean proof does not.

## Files

- [proof.md](proof.md): exact algebra, treatment of the zeros, and what the programs certify
- [lean/](lean/README.md): the Lean proof of the operator inequality, and what it does not cover
- `checks/`: the interval programs (Python with numpy and mpmath; `audit.py` also needs sympy), their logs, and `check_logs.py`, which confirms from the logs that no run left an unproved box and that the runs cover the full range of the third coordinate in each chart. It does not check the other two coordinates; that split is made in `plan_boxes.py`. `test_ffun.py`, `audit.py` and `check_formula.py` compare the programs with separate high-precision evaluations at random points; `killscan.py` is the reference formula used by the first two. [RERUN.md](checks/RERUN.md) records a full rerun on a second computer.

## Background and credit

Coopmans, Kaniewski and Schaffner (conjecture, channels, constants, reduction); Kaniewski (2016) for α = 0; Acín et al. for the tilted CHSH family.
