# Queue size in an input-queued switch grows like the number of ports, up to log factors

*31 December 2026. AI-written and AI-reviewed. The theorem, the uniform-traffic lower bound and the three exponents are proved in Lean ([statements](lean/SwitchQ/Main.lean), [report](lean/REPORT.md), [replay log](lean/replay-log.txt)). No human has checked the proof or the Lean statements. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

D. Shah, J. N. Tsitsiklis and Y. Zhong, *Optimal scaling of average queue sizes in an input-queued switch: an open problem*, Queueing Systems (2011), [doi 10.1007/s11134-011-9234-1](https://doi.org/10.1007/s11134-011-9234-1), [author copy](https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf). In our words (Section 3):

An n by n switch receives independent Bernoulli packet arrivals on each input-output pair and serves one matching per slot. The load rho < 1 is the largest row or column sum of the rates. Q*(n,λ) is the infimum of the steady-state mean total queue over stationary Markov policies for the given n and rates λ. The question asks for the infimum β of exponents such that one constant c gives Q* ≤ c·n^β/(1−ρ) for every n and every λ with ρ in (0,1). The authors conjecture β = 1.

## What is claimed

There is an absolute constant C with Q*(n,λ) ≤ C·n·(1+ln n)³/(1−ρ) for every n ≥ 1 and every λ with ρ in (0,1). For uniform traffic λᵢⱼ = ρ/n with n ≥ 2 and 1/2 ≤ ρ < 1 there is a lower bound Q* ≥ n/(16(1−ρ)), so the two bounds differ by a factor of order (1+ln n)³ there. Together they show that the source's three exponents, each an infimum, equal 1, for optimal stationary Markov policies that may depend on the rates, under independent Bernoulli arrivals.

**Idea.** Schedule in nested time blocks, hold back a margin of packets on each connection according to how strongly it is tied into the traffic graph, let each port finish on its own time scale, and send stragglers to a small clean-up queue.

## What is not claimed

- Anything about the MaxWeight policy, for which the authors state a stronger conjecture.
- The bound n/(1−ρ) without logarithms.
- An explicit or practical policy. The final policy is shown to exist, and the constant (2⁵⁵ in the Lean proof; the written estimate is about 2⁴⁵, not checked in Lean) is far too large for use.
- That the result is new.

## Files

- [proof.md](proof.md): the full written proof
- [lean/](lean/REPORT.md): a Lean proof of the same results, with its differences from the written one; [statements](lean/SwitchQ/Main.lean), [report](lean/REPORT.md), [replay log](lean/replay-log.txt)
- [PRIOR-ART.md](PRIOR-ART.md): what was searched, and what was not
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): AI review of the Lean statements and claims
- [PROVENANCE.md](PROVENANCE.md): who wrote and checked what

## Background and credit

The question and conjecture are due to Shah, Tsitsiklis and Zhong. Several steps of the method are adapted from an anonymous, AI-assisted, unrefereed preprint on uniform traffic ([Zenodo 25212400](https://zenodo.org/records/25212400)) and from T. Ameen and W. Wang ([arXiv:2610.37521v1](https://arxiv.org/abs/2610.37521)). Edge strengths and the layered cut bound follow Benczúr and Karger ([doi 10.1145/237814.237827](https://doi.org/10.1145/237814.237827)), with Karger's random-contraction cut count. All are proved again in the note.
