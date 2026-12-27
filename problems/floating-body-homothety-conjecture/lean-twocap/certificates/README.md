# Search programs and saved cells (untrusted)

Not needed to check the theorem and not used by `check.sh`. The folder layout is that of the research repository, so the programs find each other.

- `sharp-ends-work/`: exact arithmetic (`exact.js`), the cell test (`twocap2.js`), the proposal of forms Q (`propose_q.js`) and the original cover search (`cover2.js`).
- `lean-twocap-cell/search/`: `cells_*.jsonl` are the cells found by the search, `coarse_*.jsonl` the same with the meshes used in Lean. `dump_block.js` turns a `coarse` file into a Lean block file.

To compare one block with `src/`, from the package folder (Node.js needed):

    node certificates/lean-twocap-cell/search/dump_block.js certificates/lean-twocap-cell/search/coarse_436_440.jsonl Block436 | cmp - src/TwoCapBlock436.lean

Block 432 needs the two extra arguments `137 138`. `make_block.sh`, `mesh_limit.js` and `dump_kernel.sh` are kept as records; they expect the layout of the research folder.
