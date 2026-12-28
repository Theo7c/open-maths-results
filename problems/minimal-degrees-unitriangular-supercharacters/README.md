# Minimal degrees of supercharacter constituents of UT_n(q), in every characteristic

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. Conjecture 2.16 is [Lean-verified](lean/README.md); no human has checked the proof or the formal statement. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published conjecture

M. Y. Lim, *On asymptotics of unitriangular groups*, arXiv 2612.35750v1, Conjecture 2.16: for a set partition Lambda of [n] and every prime power q, N_{Lambda,e}(q) = 0 if e < d(Lambda) - (|Cr(Lambda)| + m(Lambda))/2.

Here N_{Lambda,e}(q) is the number of distinct irreducible constituents of degree q^e of the supercharacter of shape Lambda, d(Lambda) is the sum of j-i-1 over the arcs (i,j), Cr(Lambda) is the set of crossings and m(Lambda) the number of maximal chains. The source proves this bound for p >= n. Its Theorem 2.5 also gives the exact degrees for 3-noncrossing Lambda for every q.

## What is claimed

The conjecture holds for every prime power q, including p = 2 and every p < n. Equivalently (given the cited reduction): every irreducible constituent phi of lambda^S has phi(1)^2 >= q^(number of 2-chains), where lambda^S is the induced character described in [proof.md](proof.md).

## What is not claimed

- **Conjecture 1.3 (the small-degree asymptotic) is not claimed as a new result.** It follows from published results: the orbit count of Marberg (arXiv 1012.2191) with Lim's rank lemma, the older bound e >= d - |Cr| (Dipper and Guo), and Lim's own counting. It is recorded at the end of proof.md with that credit, and it is not covered by the Lean proof.
- The bound on the number of constituents (at most q^m) is not new.
- Lim's Conjecture 1.5, on the total number of irreducible characters of UT_n(q), is not addressed.

## Files

- [proof.md](proof.md): the statement and proof
- [lean/](lean/README.md): Lean proof of Conjecture 2.16 and of the bound on the number of constituents, with what it does not cover
- `checks/`: a small-case computation that does not use the proof (from inside `checks/`: `python check.py 2 7 6`, `python check.py 3 6 4`; needs numpy) and its output

## Background and credit

The conjectures: M. Y. Lim (arXiv and FPSAC 2026 extended abstract). The reduction used as input: C. André, C. André and A. Nicolás; stated also by Marberg (arXiv 1012.2191) and Le (arXiv 1008.2269). Cases that already follow from earlier work: p >= n (Lim, Proposition 2.8); 3-noncrossing Lambda, every q (Lim, Theorem 2.5); at most two 2-chains (Dipper and Guo, arXiv 1311.7294, Theorems 3.10 and 5.7); all maximal chains of even length (André, as stated by Marberg, arXiv 1012.2341, Theorem 2.2); at most two crossings (Marberg, same paper); and n <= 13, by combining Marberg's computer-assisted result there that N_{Lambda,e}(q) is a polynomial in q with Lim's Proposition 2.8. The general argument is a short extension of the rank argument in Lim's paper and of the one-subgroup argument of Dipper and Guo.
