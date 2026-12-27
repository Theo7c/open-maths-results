# Replay of this package, 27 December 2026

**PASSED.** [check.log](check.log) is the complete, unedited log of the latest replay.

- The package was exported from commit `801f977572e4956cb1e85dd112400210da5cf69c` of the private research repository into a new folder outside it. Mathlib and its dependencies were downloaded there with `lake exe cache get`, into an empty download cache. Then `check.sh` was run with `MIN_DISK_GIB=100`, under a 9 GiB memory limit.
- All 55 Lean files compiled from source. All 73 axiom reports equal `AXIOMS.txt`: 45 with standard axioms only, 28 that also use `native_decide`.
- Compile times add up to 59 minutes; the whole run took 80 minutes, with waits for a lock shared with other work. Peak memory of one compile was 6.4 GiB. Free disk before each file never fell below 143 GiB, nor available memory below 8 GiB.
- The log gives the SHA-256 of `SHA256SUMS` as it was at that commit. Since then only the download sentence in `README.md` has changed, and `SHA256SUMS` with it. No Lean file changed. This `replay/` folder is not in that list.
- `oleans.sha256` lists the hashes of the compiled files, as a record only.

An earlier replay the same day, of commit `6a5ead419f954eeb9487dd20754e9c7674a8c44b` with an already built Mathlib, also passed.

**Limits.** Run by the same AI model family as the author. The downloaded Mathlib files were trusted: its source commit was checked, its compiled files were not rebuilt. One x86_64 machine; not run on another. The package commit in the log was given by the caller, since the copy had no git data.
