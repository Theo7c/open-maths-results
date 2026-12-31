# Prior check for the three-planes case

31 December 2026, by an AI model (Claude Opus 5.6). A bounded search, not a novelty finding.

**Outcome.** No earlier proof of the three-planes case was found, the source question matches the note, and no error was found in the note's argument for three planes. Lean work can start.

## The question
- C. Meroni, B. Raita, arXiv:2509.07541v2 (TeX read; v2 is the latest version). Question 1: "Let D = D_2 x R in R^3 be a cone, with D_2 in R^2 a cone of finitely many directions. Given a finite set of points K in R^3, is the D-convex hull of K semialgebraic?" The hull is {A : f(A) <= max f(K) for all D-convex f}; D-convex means that t -> f(A+tB) is convex for all A and all B in D. "Semialgebraic" there means a Boolean combination of finitely many polynomial inequalities.
- They prove two directions (Theorem 1.4). For three directions they give only Lemma "T_3" (three points) and reasons to expect a negative answer. Question 2 concerns four points over a parallelogram.
- Randomstrasse 101, "Directional Convexity" (post of 23 February 2026, updated 5 June 2026, read). Conjecture 34: some D-convex hull of a finite set is not semialgebraic. The next sentence conjectures such an example "for any cone D consisting of three distinct planes in R^3 which all intersect in a line". The three-planes theorem contradicts that sentence only, not Conjecture 34.

## Earlier and neighbouring work
| Source | Relation |
|---|---|
| Z. He, Zenodo 25030297 "An exact three-direction hull for every four-corner parallelogram lift" | removed by Zenodo (HTTP 410), not opened. By its abstract, as quoted in search results: the four-point configuration of Question 2 only, and it says that it does not settle arbitrary finite sets. A special case |
| Z. He, Zenodo 25025394 | removed; a different, unrestricted cone |
| G. Zyskind, "A Finite Set with a Nonsemialgebraic Rank-One Convex Hull" (github.com/guyz/papers, TeX read) | rank-one 2x13 matrices. Says that three planes through a common line "is a different question" |
| Meroni, Monin, Moor, arXiv:2612.35748v1 (TeX searched) | planar hulls only |
| Angulo, Garcia-Gutierrez, arXiv:1806.08447 | one plane plus one line |
| google-deepmind/formal-conjectures, pull request 12216 (27 December 2026, open) | Lean **statement** of the three-planes sentence, marked open, with `sorry`; no proof. Its hull definition is the one used here. A comment there cites "arXiv:2612.03925v2"; at arXiv that number is an unrelated Wi-Fi paper. The link in the comment (hexagonmath.org) gives a PDF by Zyskind, which could not be rendered here |
| formal-conjectures, issue 10191 and pull request 10194 | the general Conjecture 34, statement only |

Also searched: web search (4 queries), OpenAlex (2), Semantic Scholar citations of 2509.07541 (one: Zyskind), GitHub code, repositories and issues. Not available: Google Scholar, MathSciNet, the removed deposits.

## What the arguments depend on
**Three planes (three-planes.md): no cited theorem.** It uses only standard facts: compactness (Arzela-Ascoli), closedness of finite-dimensional function spaces, one-variable convexity. All of these are in Mathlib or elementary.

**Not used for three planes**, only in any-number-of-planes.md, all cited and not proved there:
- comparison and existence for viscosity solutions (Crandall, Ishii, Lions, Theorems 3.2 and 4.1, with Perron's method);
- interior C^{2,alpha} regularity for F(D^2u)=0 with F concave and uniformly elliptic (Cabre, Caffarelli 1995, Theorem 1.2);
- boundary quadratic expansions with uniform constants at a flat boundary (Silvestre, Sirakov, arXiv:1306.6672, Theorem 1.2).

Theorem 1.4 of the source (two directions) is not used either.
