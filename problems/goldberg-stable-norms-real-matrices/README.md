# A norm on real n × n matrices is stable if and only if it is spectrally dominant

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The main theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

M. Goldberg, *Stable subnorms on finite-dimensional power-associative algebras*, [Electronic Journal of Linear Algebra 17 (2008) 359–375](https://doi.org/10.13001/1081-3810.1269), Section 3: "We conjecture that, just like in the complex case, a norm on R^{n×n} is stable if and only if it is spectrally dominant." The conjecture goes back to Goldberg, Guralnick and Luxemburg (2003).

## What is claimed

The conjecture is true for every n and every norm. A quantitative form: if S is a convex set of real n × n matrices containing the ball of radius δ ≤ 1 and every matrix in S has spectral radius at most 1, then ‖A^k‖ ≤ C(n) δ^{−3} for all A in S and k ≥ 0.

## What is not claimed

The constant is explicit but far from sharp. Nothing is claimed for norms on proper subalgebras.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: floating-point illustration only, not used in the proof (`python check.py`, 15 seconds).

## Background and credit

The conjecture: Goldberg, Guralnick, Luxemburg. The complex case: Friedland and Zenger (1984). Cases of the real conjecture: Goldberg and Luxemburg (absolute norms), Goldberg (quasimonotone norms). The proof uses the Kreiss matrix theorem (Kreiss 1962; sharp constant Spijker 1991) and a Chebyshev-type (Bernstein–Walsh) bound for polynomials.
