# Three-point planes in rank-4 gammoids

*Work in progress, 28 December 2026. AI-written and AI-reviewed: Claude (same family), an earlier Gemini Neon review, then a final GPT Sol review. Not peer reviewed; novelty and priority are not established. The theorem is [Lean-verified](lean/README.md); no human has checked that the Lean statement matches the conjecture. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

No earlier proof or disproof was seen in a limited search on 28 December 2026 (see [prior art](PRIOR-ART.md)).

## The published conjecture

J. Geelen, B. Gerards and G. Whittle, *Triples in matroid circuits*, arXiv 2611.20960v2, Conjecture 3.2:

> Every rank-4 gammoid either has a three-point plane or it is the union of two skew long-lines.

Definitions, as in the source:

- A **gammoid** on a set Z comes from a directed graph containing Z and a vertex set X: the rank of W ⊆ Z is the largest number of disjoint directed paths from W to X.
- A **point**, **line** or **plane** is a flat of rank 1, 2 or 3. A point is a set, not an element, so parallel elements count once.
- A line is **long** if it has at least three points. Two lines are **skew** if their union has rank 4.

How we read the statement:

- A **three-point plane** is a plane with exactly three points. The source does not define the phrase separately; with "at least three" every rank-4 matroid would qualify.
- Loops and parallel elements are allowed; only points are counted. The matroid has rank exactly 4.
- We take matroids and graphs to be finite and "disjoint" to mean vertex-disjoint, the usual definition of a gammoid (the quoted section does not say). The ground set may be any subset of the vertices.

## What is claimed (candidate full resolution)

The conjecture is true, for all finite directed graphs, including those with cycles. The full argument is in [proof.md](proof.md).

In outline: a counting inequality for long lines (Lemma 1, already published by others) gives a point on at most two long lines. Looking at the gammoid from that point, a version of the Sylvester-Gallai theorem that avoids one chosen point (Lemma 2) produces a three-point plane, unless the points lie on two skew long lines.

## What is not claimed

- **Lemma 1 is not ours to claim.** It is already published: Z. Chen and Z. Li, *Excluding a line from gammoids*, arXiv 2609.21315, Proposition 1.3. The proof here was written before we knew of it; the two proofs have not been compared.
- That the result as a whole is new. Lemma 2 is not new: it follows by projective duality from Corollary 6 of Lenchner and Brönnimann, Geombinatorics 16(1), 2006.
- Anything about all rank-4 real-representable matroids. There the statement fails: Bonnice and Kelly, and Hansen, give other configurations with no three-point plane. The source says the full characterisation is open.

## Lean

The theorem is proved in Lean for all finite directed graphs, by a route that differs from the written proof in Lemma 1, Lemma 2 and Step 4.2(ii). So Lean confirms the theorem, not those written arguments. See [what is and is not covered](lean/README.md).

## Files

- [proof.md](proof.md): statement and proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- [checks/](checks/README.md): two small test scripts. They are evidence only; the proof does not use them.

## Background and credit

The conjecture is due to Geelen, Gerards and Whittle. T. S. Motzkin (1951) proved that every rank-4 real-representable matroid has an ordinary plane (a line plus a point), and observed that two skew long lines have no three-point plane. If there are no long lines, an ordinary plane has exactly three points, so that case was already known. The proof also cites standard facts: gammoids are closed under minors and real-representable (Oxley, *Matroid Theory*), Menger's theorem, the Sylvester-Gallai theorem and the de Bruijn-Erdős theorem.
