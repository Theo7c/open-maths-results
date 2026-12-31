# Robust self-testing from tilted CHSH inequalities (computer-assisted)

*30 December 2026. AI-written and AI-reviewed. Conjecture 1 is [proved in Lean](lean/REPORT.md), including the step from the operator inequality to the conjecture. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

T. Coopmans, J. Kaniewski and C. Schaffner, *Robust self-testing of two-qubit states*, [arXiv:1902.00870v4](https://arxiv.org/abs/1902.00870) (Phys. Rev. A 99, 052123 (2019)), Conjecture 1: for α ∈ [0,2) a state that achieves tilted CHSH violation β_α has extractability at least s_α β_α + μ_α, with explicit constants s_α and μ_α. The authors report that the operator inequality behind it "turns out to be much harder and we were not able to do it analytically".

## What is claimed

Conjecture 1 holds for every α ∈ [0,2): every finite-dimensional state, pure or mixed, with any two-outcome measurements, that reaches tilted CHSH violation β has extractability at least s_α β + μ_α. [Lean proves this](lean/REPORT.md) from start to finish. There is also a written [proof](proof.md) of the operator inequality behind it, by exact algebra plus an interval-arithmetic computation; Lean proves the same inequality with a [different computation](lean/README.md).

## What is not claimed

The infinite-dimensional case and the source's other results are not claimed. The written proof cites the paper's Section III for the step to the conjecture and relies on the supplied programs and on the interval library; the Lean proof does not.

## Files

- [proof.md](proof.md): exact algebra, treatment of the zeros, and what the programs certify
- [lean/REPORT.md](lean/REPORT.md): the Lean proof of Conjecture 1 and how it reads the source
- [lean/README.md](lean/README.md): the operator inequality inside it
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): the AI review of the Lean statements and proof
- `checks/`: the interval programs (Python with numpy and mpmath; `audit.py` also needs sympy), their logs, and `check_logs.py`, which confirms from the logs that no run left an unproved box and that the runs cover the full range of the third coordinate in each chart. It does not check the other two coordinates; that split is made in `plan_boxes.py`. `test_ffun.py`, `audit.py` and `check_formula.py` compare the programs with separate high-precision evaluations at random points; `killscan.py` is the reference formula used by the first two. [RERUN.md](checks/RERUN.md) records a full rerun on a second computer.

## Background and credit

Coopmans, Kaniewski and Schaffner (conjecture, channels, constants, reduction); Kaniewski (2016) for α = 0; Acín et al. for the tilted CHSH family.
