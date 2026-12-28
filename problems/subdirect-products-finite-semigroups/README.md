# When does C × S have only countably many subdirect products?

*Work in progress. AI-written and AI-reviewed; not peer reviewed; novelty not established. The theorems have a separate [Lean (computer-checked) proof](lean/README.md); this written text has not itself been checked line by line in Lean. 28 December 2026. Scope: **full resolution (candidate)** of two published questions. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).*

## The published questions

A. Clayton, C. Reilly and N. Ruškuc, *A characterisation of semigroups with only countably many subdirect products with ℤ*, [arXiv:2404.18122v1](https://arxiv.org/abs/2404.18122), Section 5; Bull. Aust. Math. Soc. 111(2), 314–323 (published online 4 October 2024), [doi:10.1017/S0004972724000613](https://doi.org/10.1017/S0004972724000613). The first two of its three closing questions:

(a) "Is it true that if S is a finite regular semigroup, then there are only countably many subdirect products in any G × S, where G is a finitely generated abelian group."

(b) "Characterise all finite semigroups S with the property that for every finitely generated commutative semigroup C there are only countably many subdirect products in C × S."

A *semigroup* is a set with an associative multiplication. A *subdirect product* in C × S is a subsemigroup of C × S in which every element of C and every element of S appears as a coordinate.

## What is claimed

**(a) No.** Take G = ℤ² and S = {0, 1} with ordinary multiplication. S is finite and regular, but G × S has continuum many subdirect products. More precisely, for G finitely generated abelian of torsion-free rank r, and S any finite semigroup, the number of subdirect products in G × S is

- finite, if r = 0 or S is simple (has no proper ideal);
- for r = 1: countable if S is regular, continuum many if not;
- continuum many, if r ≥ 2 and S is not simple.

So it is countable for every such G exactly when S is simple.

**(b) Exactly the left groups and the right groups.** A left group is a direct product L × H, where H is a group and L is a set with the multiplication xy = x; right groups are the mirror image. One test case is enough: if S is neither, then already ℕ₀² × S has continuum many subdirect products.

Both answers are the same whether subdirect products are counted as subsets or up to isomorphism. The questions do not say which is meant.

## Limits

- **GitHub code search, narrowed:** done on 28 December 2026 with the arXiv number of the second paper, the phrase "countably many subdirect products" and the exact title of the source paper; nothing answers the questions. The code search for the source paper's own arXiv number was not completed (GitHub timed out twice), so that term is **not checked**; the title and phrase searches stand in for it (see [prior art](PRIOR-ART.md)).
- Not read or not searched: MathSciNet, zbMATH, Google Scholar, Conjectures.io (server error), the MathOverflow and Mathematics Stack Exchange sites directly, and the contents of the public collections `prove2me/formalpedia`, `facebookresearch/atlas-lean` and `lefttosolve2/open-math-agents`. Papers citing the sources were mostly judged by title only. Any of these could word the questions differently, or already answer them.
- Written by AI and reviewed twice by AI (one reviewer from the same model family as the author, one from a different family). No human mathematician has checked it. That is not peer review.
- The separate Lean proof covers both questions and Theorems A and B. It does not cover the third closing question, the remark in the written proof that ℤ² × {0, 1} is the smallest example, or novelty. It verifies the theorems, not each step of the written proof. Claude Sonnet and Gemini Helium checked that its statements match the questions and theorems; they did not check the Lean proofs themselves, which the Lean program checks.
- Novelty is not established. The search was bounded; [prior art](PRIOR-ART.md) lists what was not searched. The argument is short, so an unnoticed earlier proof is a real possibility.
- The case r = 1 with S regular in (a) uses the Main Theorem of the source paper, and the case r = 1 with S not regular uses its Proposition 4.1(1). Neither is reproved in the written proof; the separate Lean proof proves both cases without citing them. The "no" in (a) and the whole of (b) do not use them.
- The third closing question (bicyclic monoid, free monogenic inverse monoid) is not addressed.
- The program in `checks/` tests a few small cases. It is not a proof.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): separate Lean proof of Theorems A and B and both answers, with what it does not cover
- [checks/check_small.py](checks/check_small.py): small sanity checks (`python check_small.py`, a few seconds); its output is in [checks/output.txt](checks/output.txt)
- [PROVENANCE.md](PROVENANCE.md): who did what, and when
- [PRIOR-ART.md](PRIOR-ART.md): earlier work and the limits of the search

## Background and credit

The questions, and the theorem for ℤ × S, are due to Clayton, Reilly and Ruškuc.

- **For (a).** The same authors proved that ℤ × ℤ has continuum many semigroup subdirect products up to isomorphism ([arXiv:2311.04994v3](https://arxiv.org/abs/2311.04994v3), Main Theorem and Proposition 3.11). That is another route to the counterexample: put each such A ⊆ ℤ² into (ℤ² × {0}) ∪ (A × {1}). The proof here uses a simpler family of half-planes.
- **For (b).** Question 4.2 of Clayton and Ruškuc ([arXiv:1803.08091](https://arxiv.org/abs/1803.08091), [doi:10.1017/S1446788718000605](https://doi.org/10.1017/S1446788718000605)) already asked the version with one fixed infinite factor: for which finite T does S × T have only countably many non-isomorphic subsemigroups or subdirect products, and does the answer depend on S? Theorem B settles the subdirect-product part of that question when the fixed factor is ℕ₀². It does not settle the question for other fixed factors, or for subsemigroups.
