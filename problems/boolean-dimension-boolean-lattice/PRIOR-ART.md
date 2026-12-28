# Prior art

28 December 2026. A bounded search, not a novelty finding. "No earlier proof found" does not mean "new".

**Outcome.** The linear bound for GT oracles follows at once from CLV (2019), and linear bounds for the same query model were known earlier for another function (Gröger and Turán 1991, inner product). No source found applies it to Boolean dimension or states bdim(B_n) = Θ(n). GitHub: every queued search was answered (COMPLETE, 28 December 2026, 19:52 UTC), and no answer was found among the hits read.

| Source | What it has |
|---|---|
| [arXiv:2307.16671v2](https://arxiv.org/abs/2307.16671v2) (Order 2024, [doi](https://doi.org/10.1007/s11083-024-09666-w)) | the question; n/log(n+1) ≤ bdim(B_n) ≤ ⌈5n/6⌉. v2 is the latest arXiv version |
| CLV, [LIPIcs.CCC.2019.14](https://doi.org/10.4230/LIPIcs.CCC.2019.14) | Lemmas 3.4 to 3.7 and 4.9: the method. Lemma 4.9 is stated only for equality oracles, but Lemma 3.5 is said to hold for GT too, which gives P^GT(DISJ_n) = Ω(n). The paper says the GT-oracle model "was introduced as real communication by Krajíček" |
| Stabbing Planes, [arXiv:1710.03219v3](https://arxiv.org/abs/1710.03219), Theorem 20 (statement and surrounding text read, proof not checked) | real communication for disjointness needs at least about n^(1/5) rounds (log factors aside). It adds that CLV improved this to Ω(n/log² n). Both are weaker than the linear bound that CLV's lemmas give |
| T. Werby, "Every function of (1/4 − ε)N halfspaces has exponentially small correlation with inner product", [Zenodo](https://doi.org/10.5281/zenodo.25293439) (December 2026; the introduction, credits and Remark 4.1 read) | decision trees with queries [a(x) ≥ b(y)], the same model as Remark (a) in proof.md §7. A linear bound for **inner product**, also derived there from CLV's lemmas. A word search found no mention of disjointness, inclusion or Boolean dimension. AI-written, by its own statement |
| H. D. Gröger and G. Turán, ICALP 1991, LNCS 510, 707-718 (proceedings text not read; as reported by Werby, who cites the 1990 UIC report No. 44; a [September 1990 report version](https://homepages.math.uic.edu/~gyt/papers/GrogerTuranICALP.pdf) was read by the cross-family final reviewer, not by us) | Lemma 1 has the four-rectangle split for equal-size sets, before CLV; linear bounds for inner product, extended in §5 to arbitrary separable tests. The final reviewer found no disjointness or Boolean-dimension result in the report |
| [arXiv:2312.12615](https://arxiv.org/abs/2312.12615), [arXiv:2609.05166](https://arxiv.org/abs/2609.05166) | restate the 5n/6 bound; no answer (read at the start of the project) |
| [arXiv:2512.10413](https://arxiv.org/abs/2512.10413) | local dimension of B_n, a different parameter |
| [Zenodo 25577811](https://doi.org/10.5281/zenodo.25577811) (23 December 2026) | bdim(1, B_n) = Θ(n/log n) for singletons against sets; leaves bdim(B_n) open. AI-written and AI-checked |

## Searched today

- **Works citing the question:** OpenAlex 6, Semantic Scholar 5. All are in the table except arXiv:2303.08945 (convex geometries) and a paper on prime semigroups (doi 10.1080/00927872.2025.2578211), judged unrelated by title.
- **"Boolean dimension":** OpenAlex titles and abstracts since 2024 (5), arXiv (13), DataCite (20), Hexagon (0). No later paper on bdim(B_n). Palomar returned a list whose first entry was unrelated; the rest was not read.
- **Web:** four searches (the question; GT oracles and disjointness; real communication and disjointness; Gröger and Turán). No earlier answer found.
- **Works citing CLV:** OpenAlex, 37 or more titles read (it counts 41). Abstracts read for six of them; one is the Werby note above. No title mentions Boolean dimension.
- **Local copies of public proof collections,** for the paper number and "Boolean dimension": openai/math, trureturing (default branch), solved-conjectures (both branches), open-math-results, BoundlessResearch/OpenProblems, unsolved-science, OpenProblemsInNLA, blakestone-x/math, kourovka-lean, formal-conjectures, formal-papers (also 2023 and 2025), lean-receipts, sniper, count-ex-machina, pipeline-math, math-solutions, open-problems-catalog, xiaoti-kuangzuo, discrete-notes, TheJustinSunPrize/awards. Hits in trureturing and formal-papers were opened and are unrelated. Sniper hits were judged by folder and problem title: subset sums, and eigenspaces of the inclusion matrix.
- **GitHub repositories and issues** ("2307.16671", "Boolean dimension", "boolean dimension lattice"): answered. Eight mathematical hits opened, none on bdim(B_n). The closest are a lean4human repository and trureturing issue 46073, both on relative against Boolean dimension (Question 5 of arXiv:2609.05166).
- **GitHub code:** answered. The code search was narrowed to "2307.16671" (5 hits) and "Boolean dimension" (6,880 hits, the first 100 listed by the tool); "boolean dimension lattice" was left out. Five files that could be mathematical were opened: a blog post linking the question paper, two arXiv listings, the abstract of "Cliquewidth and dimension", and one unrelated file. The other listed files were judged by name and look like unrelated software or data.

## Not checked

- The 6,780 GitHub code hits for "Boolean dimension" beyond the first 100.
- Most of the 8,409 GitHub issue hits for "Boolean dimension": only the first 100 were read by the search tool, and those listed were mostly programming errors.
- GitHub code for any other wording, such as "bdim", "Boolean realizer", or GT-oracle or real-communication phrases.
- Not read: Krajíček 1998; Hrubeš-Pudlák; Nešetřil-Pudlák 1989; Gambosi-Nešetřil-Talamo; the 1991 proceedings text of Gröger-Turán (a 1990 report version was read by the final reviewer, not by us). In particular, whether a linear real-communication bound for disjointness is already stated somewhere.
- The texts of most works citing CLV (titles only), and works citing Gröger-Turán 1991.
- The journal text of the question paper, compared with arXiv v2.
- conjectures.io (down, HTTP 522). File contents of formalpedia and atlas-lean (file names only: nothing relevant).
- open-math-agents, kiwi-math-slopdrop, ai-math-results and the graph-theory-AI repositories: no local copy.
- MathOverflow and Math.SE directly, Google Scholar, MathSciNet, figshare and OSF directly, Evidence Press, aixiv.online, Prove2Me, mathdiscoveries.org.
