# Queue size in an input-queued switch grows like the number of ports, up to log factors

*Work in progress, 29 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0.*

## The published question

D. Shah, J. N. Tsitsiklis and Y. Zhong, *Optimal scaling of average queue sizes in an input-queued switch: an open problem*, Queueing Systems (2011), [doi 10.1007/s11134-011-9234-1](https://doi.org/10.1007/s11134-011-9234-1), [author copy](https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf). In our words (Section 3):

An n by n switch receives independent Bernoulli packet arrivals on each input-output pair and serves one matching per slot. The load rho < 1 is the largest row or column sum of the rates. Q*(n,λ) is the least steady-state mean total queue over stationary Markov policies for the given n and rates λ. The question asks for the infimum β of exponents such that one constant c gives Q* ≤ c·n^β/(1−ρ) for every n and every λ with ρ in (0,1). The authors conjecture β = 1.

## What is claimed

There is an absolute constant C with Q*(n,λ) ≤ C·n·(1+ln n)³/(1−ρ) for every n ≥ 1 and every λ with ρ in (0,1). With a matching lower bound of order n/(1−ρ) for n ≥ 2, the infimum is β = 1, for optimal policies that may depend on the rates.

**Idea.** Schedule in nested time blocks, hold back a margin of packets on each connection according to how strongly it is tied into the traffic graph, let each port finish on its own time scale, and send stragglers to a small clean-up queue.

## What is not claimed

- Anything about the MaxWeight policy, for which the authors state a stronger conjecture.
- The bound n/(1−ρ) without logarithms.
- An explicit or practical policy. The final policy is shown to exist, and the constant (about 2⁴⁵) is far too large for use.
- That the result is new.

## Files

- [proof.md](proof.md): the full proof, on paper
- [PRIOR-ART.md](PRIOR-ART.md): what was searched, and what was not
- [PROVENANCE.md](PROVENANCE.md): who wrote and checked what

## Background and credit

The question and conjecture are due to Shah, Tsitsiklis and Zhong. Several steps of the method are adapted from an anonymous, AI-assisted, unrefereed preprint on uniform traffic ([Zenodo 25212400](https://zenodo.org/records/25212400)) and from T. Ameen and W. Wang ([arXiv:2610.37521v1](https://arxiv.org/abs/2610.37521)). Edge strengths and the layered cut bound follow Benczúr and Karger ([doi 10.1145/237814.237827](https://doi.org/10.1145/237814.237827)), with Karger's random-contraction cut count. All are proved again in the note.
