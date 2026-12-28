# Computer checks for the band 3t < −det ≤ 4t

These scripts check computations in the note *Similar implies strong shift equivalent for 2x2 matrices with 3t < −det ≤ 4t* (file `band-3t-4t.md`). Here t is the trace, p = −det and e = p − 3t. "Strong shift equivalent" (SSE) is over the nonnegative integers.

Python 3, standard library only, one process. Run the commands from this folder.

## What each script checks

| Script | What it does | Run | Time on a laptop |
|---|---|---|---|
| `verify_band_census.py` | The case t ≤ 21. Lists all 20,103 matrices, sorts them into 596 similarity classes, multiplies out every chain in the certificate and checks that each class is connected. | `python verify_band_census.py` | a few seconds |
| `verify_band_runs.py` | For 22 ≤ t ≤ 60: the runs and words of section 5.2, the single gaps of 5.1 and the bridges of 5.3, with explicit factors. Also the Theorem 1 chain for 8 ≤ t ≤ 200 and a bounded grid of Theorem F chains. | `python verify_band_runs.py` | about 3 minutes |
| `band_census.py` | Builds the certificate `band_census_cert.json.gz`. Not needed to check it. | `python band_census.py` | about 1 minute |
| `search_chains.py` | The bounded search that produced `found_chains.json`. Not needed to check anything. | `python search_chains.py 20` | under 5 minutes |

The two `verify_` scripts print `PASS` or `FAIL` and exit with code 0 or 1. `verify_band_census.py` shares no code with the builder: it decides similarity by reduced binary quadratic forms (or a triangular form when the discriminant is a square), not by walking the river. `verify_band_runs.py` takes its matrix list and similarity test from `verify_band_census.py`.

## What is explicit

In `verify_band_census.py`, explicit means a list of nonnegative factor pairs that is multiplied out.

- 19,519 of the 19,529 edges in the certificate are explicit.
- Four values need longer chains, found by a generic search (splitting, merging and shearing states, matrices of size at most 4): (t,p) = (5,19), (6,19), (6,23), (7,23).

For 22 ≤ t ≤ 60 every bridge in `verify_band_runs.py` is explicit except the one at e = 5 below.

## What stays cited

The cited result is E. Jeandel, *Combinatorial Search for Strong Shift Equivalence*, arXiv:2609.03567, Theorem 3, case k = 3: for all nonnegative integers x, y, z,

    [[x+z, x+4z], [y+3z, y+z]]  ~  [[x+z, (x+4z)(y+3z)], [1, y+z]].

Its chain is not part of the Python certificate here. The Lean package in `../lean-band/` includes it, transcribed from Jeandel's companion page and credited to him. It is used:

- for t ≥ 22, at e = 5;
- for t ≤ 21, at ten values: (t,p) = (5,17), (8,29), (9,29), (9,31), (10,31), (12,37), (12,41), (14,47), (16,53), (18,59).

So `PASS` means the claim holds *given that theorem* at these places. The search did not find chains for the ten values; that does not show that no short chain exists.

## What is not covered

- **Large t.** `verify_band_runs.py` tests 22 ≤ t ≤ 60 only. For larger t the argument is the written proof in the note; these scripts do not prove it.
- **The period lemma** (input 5 of the note, used at e = 5). For 22 ≤ t ≤ 60 the script finds every class connected without it. For larger t it remains an input of the proof.
- **Identities in t, m, n.** The factor tables are multiplied out for particular numbers, not symbolically.
- **The river description** (section 3). The census check does not depend on it. The run check assumes it when it reduces the question to runs, although the final connectivity test uses the independent similarity test.
- **Section 4.3** (four-state bridge) and the aside on other signs in 4.2 are not checked. Neither script needs them.
- Nothing is said about p > 4t.

The note and these checks have not been reviewed by a human mathematician.

## Files

- `band_census_cert.json.gz`: for each (t,p) the matrices, the classes and the edges. An edge carries either its factor pairs or, if cited, the values (x,y,z).
- `found_chains.json`: the chains from the search. They are checked like any other chain. The search settings varied between runs, so running `search_chains.py` again may give different chains.
