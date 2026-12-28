# A cubic whose second iterate is a product of three cubics

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The main theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

P. Illig, R. Jones, E. Orvis, Y. Segawa and N. Spinale, *Newly reducible polynomial iterates*, [arXiv:2008.01222v1](https://arxiv.org/abs/2008.01222) (Int. J. Number Theory 17 (2021)), Question 1.9: "Does there exist f ∈ Q[x] such that deg f = 3 and f² is newly reducible with three distinct factors, each of degree 3?" (f² is the second iterate; newly reducible means f itself is irreducible.)

## What is claimed

Yes. With f(x) = −(8/21)(9x³ − 126x² + 581x − 896), f is irreducible over Q and

    f(f(x)) = (64/21609)(12x³ − 182x² + 903x − 1456)(36x³ − 504x² + 2345x − 3633)(108x³ − 1386x² + 5901x − 8351),

with three distinct irreducible cubic factors. This can be checked by multiplying out.

## What is not claimed

f has rational, not integer, coefficients and is not monic. Nothing is said here about integer or monic examples, or about how many examples exist.

## Files

- [proof.md](proof.md): the example and a hand proof
- [lean/](lean/README.md): Lean proof of the example, with what it does not cover
- `checks/`: two independent exact checks, about 2 seconds each (`python verify_example.py` needs sympy).

## Background and credit

The question and the framework are due to the authors above. Their Proposition 5.3 already gives the quadratic formula for the second and third roots over a given root of f in the three-factor case; step 3 of our proof derives the same relation again. J. König's [arXiv:2611.02434](https://arxiv.org/abs/2611.02434) studies newly reducible iterates further.
