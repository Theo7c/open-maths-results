# Recovering the conductances of critical canonical cylindrical networks

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

T. Lam and P. Pylyavskyy, *Inverse problem in cylindrical electrical networks*, [arXiv:1104.4998v1](https://arxiv.org/abs/1104.4998) (SIAM J. Appl. Math. 72 (2012)), Conjecture 6.3(3′): "If a cylindrical electrical network is critical canonical, then the conductances corresponding to all crossings involving wires of types (I) and (II) can be recovered uniquely. The conductances corresponding to crossings of wires of type (I) and type (III) can be recovered up to the electrical R-matrix action."

## What is claimed

This part of the conjecture is true.

## What is not claimed

**Only part (3′) of Conjecture 6.3 is proved.** The data are the *universal* response matrix of the source, which records winding; part (3′) does not name the data, and it is read here as in part (2′) and the introduction of the source. With the ordinary response matrix, which adds up all windings, recovery can fail (Esser 2000, for 3 rays and 2 circles). Parts (1′), (2′) and (5′) are not; one step towards (2′) is included (the response determines how the wire ends are joined and the number of closed wires). Partial results on those three parts are on [a separate page](../cylindrical-networks-equivalence-and-strata/README.md). The last step uses the source's own Theorem 6.2. The journal wording was not compared with the preprint.

## Files

- [proof.md](proof.md): full proof
- `checks/`: floating-point tests on random small networks (`python check.py 0 100`), and a search for all positive solutions on small examples (`python fibre.py 1 1 2 15`; the arguments are seed, k, m and number of random starts).

## Background and credit

Lam and Pylyavskyy (conjecture, the grid case and the electrical R-matrix); Fomin (walk determinants); Curtis, Ingerman and Morrow, and de Verdière, for the planar disc case. Related: [arXiv:1203.1256](https://arxiv.org/abs/1203.1256), [arXiv:1812.01517](https://arxiv.org/abs/1812.01517).
