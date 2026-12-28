# (a,1)-DP-colourable does not imply (2a,2)-DP-colourable, for every a ≥ 3

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. The answer is [Lean-verified](lean/README.md); no human has checked the proof, or that the Lean statement matches the question. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

**Read this first.** For large a the answer "no" already follows from the method of X. Hu and J. Li ([arXiv:2611.03151v2](https://arxiv.org/abs/2611.03151v2), 8 November 2026): the parameters in their proof give every a ≥ 11568, by a short argument that they do not state ([prior art](PRIOR-ART.md)). Only small a is added here: no source found covers 3 ≤ a ≤ 11567. We have not determined whether known methods already cover smaller a; the only claim about 3 ≤ a ≤ 11567 is that we found no published source for it. The main case is a = 3, with a graph on 121 vertices.

## The published question

D. Dominik, H. Kaul and J. A. Mudrock, "A Note on Fractional DP-Coloring of Graphs", [arXiv:1910.03416v4](https://arxiv.org/abs/1910.03416v4), Question 4: "If G is (a,b)-DP-colorable, does it follow that G is (at,bt)-DP-colorable for each t ∈ ℕ?" The authors add: "Question 4 is open. We suspect the answer is no". D. Dominik and J. A. Mudrock, [arXiv:2604.13212v2](https://arxiv.org/abs/2604.13212v2), repeat it as Question 3 and say that it "remains open".

## What is claimed

No. For every a ≥ 3 there is a graph that is (a,1)-DP-colourable but not (2a,2)-DP-colourable; for a = 3 it has 121 vertices. For a ≤ 2, (a,1)-DP-colourable does imply (at,t)-DP-colourable for all t.

## What is not claimed

- **Not claimed as the first route to a "no".** For large a the answer "no" follows from the method of X. Hu and J. Li ([arXiv:2611.03151v2](https://arxiv.org/abs/2611.03151v2), 8 November 2026) by a short argument that they do not state (a ≥ 11568 with their parameters; this number is not optimised and smaller values are likely reachable). What was not found elsewhere is small a, in particular a = 3, with 121 vertices. See [prior art](PRIOR-ART.md).
- Nothing for b ≥ 2 (for instance (5,2) to (10,4)), and nothing for t ≥ 3 in the counterexamples.
- Not that 121 vertices is the minimum.
- The journal version (Discrete Mathematics 347 (2024) 114123) was not read, so its question number and wording are unchecked.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of everything under "What is claimed", with what it does not cover
- [checks/check.py](checks/check.py): checks the bad cover for a = 3 and the counting bound in Lemma 1 (`python check.py`, no packages needed, a few seconds). Both programs passed, see [provenance](PROVENANCE.md).
- [checks/related_gadgets.py](checks/related_gadgets.py): supports the comparison in [prior art](PRIOR-ART.md); not part of the proof (`python related_gadgets.py`).

## Background and credit

Dominik, Kaul and Mudrock (question). Bernshteyn, Kostochka and Zhu, [arXiv:1801.07307](https://arxiv.org/abs/1801.07307) (fractional DP-colouring). Erdős, Rubin and Taylor asked the list-colouring version; Dvořák, Hu and Sereni, [arXiv:1806.03880](https://arxiv.org/abs/1806.03880), Theorem 2 and concluding remarks, answered it negatively for (a,1) and (2a,2) with every a ≥ 4. Hu and Li, [arXiv:2611.03151](https://arxiv.org/abs/2611.03151), and Y. Gu and R. Xu, [arXiv:2611.03236](https://arxiv.org/abs/2611.03236), settled a = 3 for lists. Building the final graph from a small gadget, many copies and a few extra vertices is the device used in those papers. The fact χ_DP(C_n) = 3 is quoted from arXiv:1910.03416v4.
