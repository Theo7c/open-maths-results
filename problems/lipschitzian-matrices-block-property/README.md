# Property (B) is sufficient for a matrix to be Lipschitzian

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The conjectured implication is [Lean-verified](lean/README.md) for every n. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

G. S. R. Murthy, T. Parthasarathy and B. Sriparna, SIAM J. Matrix Anal. Appl. 19 (1998) 898–905, after Theorem 3.2: "Our conjecture is that property (B) is also sufficient condition for a matrix to be Lipschitzian." (Lipschitzian: the solution map of the linear complementarity problem is Lipschitz continuous.)

## What is claimed

The proof shows that the conjecture is true for every n. A formally weaker hypothesis, stated in the proof, is enough.

## What is not claimed

The necessity of property (B) is not our contribution: it is Theorem 3.2 of the source together with Stone (1997). With it, property (B) characterises Lipschitzian matrices, and a conjecture of R. E. Stone, that nondegenerate INS-matrices are Lipschitzian, follows. The written proof cites those results; the Lean proof does not need them. The related property (B*) rests on a theorem of Murthy, Neogy and Thuijsman (1999), which is cited and not in Lean.

**An earlier answer is possible.** The survey by Murthy, Sivakumar and Sushmitha, *T. Parthasarathy's contributions to complementarity problems* (Ann. Oper. Res. 287 (2020) 867–894, [doi 10.1007/s10479-018-2939-3](https://doi.org/10.1007/s10479-018-2939-3)), could not be opened. It lists the 1998 paper among its references, so it may report that the conjecture has been settled. The proof does not use it. See [prior art](PRIOR-ART.md) for this and the other sources we could not read.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the Theorem and of the equivalences without property (B*), with what it does not cover
- `checks/`: random small-matrix tests, illustration only (`python verify.py 3 200 7 25`; needs numpy).

## Background and credit

Murthy, Parthasarathy, Sriparna (1997, 1998); R. E. Stone (1981 thesis, 1997); Murthy, Neogy, Thuijsman (1999); Gowda (1992/93); Gowda and Sznajder (1996, 1997); Cottle, Pang and Stone, *The Linear Complementarity Problem*.
