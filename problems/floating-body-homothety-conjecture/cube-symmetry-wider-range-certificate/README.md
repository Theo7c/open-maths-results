# Certificate for the wider-range cube-symmetry note

Programs and stored outputs used in [cube-symmetry-wider-range.md](../cube-symmetry-wider-range.md). The programs were written by the author of the note (Claude Opus 5.6, Anthropic) and are byte for byte the ones that were reviewed; files with Windows line endings keep them. Not a Lean proof.

| File | What it is |
|---|---|
| `wcheck.py` | the cells, the tables and the exact test `verify`; also a floating-point search for weights |
| `wcheck2.py` | imports `wcheck.py`; only the search for weights differs |
| `cover.py` | reads `out/p*.out` and `out/q*.out` and checks that the accepted closed λ-cells cover [.296,.500] |
| `tau.py` | the volume bound, in exact arithmetic |
| `runall.sh`, `runlow.sh` | the run scripts, as used |
| `out/p01` to `p11` | accepted λ-cells from .323 to .500, by `wcheck.py` |
| `out/q01` to `q03` | accepted λ-cells from .296 to .323, by `wcheck2.py` |
| `out/tau_*.out` | the volume tests in section 5 of the note |

**Which parts of the outputs count.** A λ-cell counts only if its line says `PROVED`. `q03.out` also contains two cells marked `OPEN`, and ends with `NOT ALL PROVED`; only its first cell is used. The two scripts also run batches that the note does not use (`runall.sh`: `p12` to `p19`; `runlow.sh`: `q04` to `q10`, and the other cells of `q03`). The outputs of those extra batches are not included.

**Weights are not stored.** A re-run searches for them again, in floating point, and then applies the exact test. The weights, and so the printed slack and the counts per level, may differ a little from the stored ones. What counts is that each cell is reported `PROVED`.

## Commands

Run from this folder. A re-run overwrites files in `out/`, so work in a copy if you want to compare. Do not use `python -O`: the programs rely on `assert`.

    export OPENBLAS_NUM_THREADS=4 NUMBA_NUM_THREADS=4 PYTHONWARNINGS=ignore

The 33 ratio cells that are used (one command at a time; keep the order of the cells, because `wcheck2.py` starts each search from the previous one):

    python wcheck.py 40 1 20 5 60 1000 490:500 480:490 470:480 460:470 > out/p01.out
    python wcheck.py 40 1 20 5 60 1000 450:460 440:450 430:440 420:430 > out/p02.out
    python wcheck.py 40 1 20 5 60 1000 410:420 400:410 395:400 390:395 > out/p03.out
    python wcheck.py 40 1 20 5 80 1000 385:390 380:385 375:380 370:375 > out/p04.out
    python wcheck.py 40 1 20 5 80 1000 365:370 360:365 355:360 350:355 > out/p05.out
    python wcheck.py 56 1 14 5 80 1000 345:350 > out/p06.out
    python wcheck.py 56 1 14 5 80 1000 340:345 > out/p07.out
    python wcheck.py 56 1 14 5 100 1000 335:340 > out/p08.out
    python wcheck.py 56 1 14 5 100 1000 331:335 > out/p09.out
    python wcheck.py 56 1 14 5 120 1000 327:331 > out/p10.out
    python wcheck.py 56 1 14 5 120 1000 323:327 > out/p11.out
    python wcheck2.py 56 1 14 5 80 1000 319:323 315:319 311:315 > out/q01.out
    python wcheck2.py 56 1 14 5 80 1000 307:311 303:307 299:303 > out/q02.out
    python wcheck2.py 56 1 14 5 100 1000 296:299 > out/q03.out

Coverage, then the volume bound and its control, then the three other volume tests shown in the note:

    python cover.py
    python tau.py 37/125 6/25 40 22 56
    python tau.py 1/2 7/50 40 22 56
    python tau.py 37/125 47/200 40 22 56
    python tau.py 37/125 19/80 40 22 56
    python tau.py 37/125 121/500 40 22 56

The last one is expected to print `NOT PROVED`. `bash runall.sh` and `bash runlow.sh` run all batches, including those not used.

## Versions and run times

Python 3.12.5, NumPy 2.3.5, numba 0.63.1.

The times printed in the stored outputs, for the 33 cells used, add up to about 13 minutes (377 s for `p01` to `p11`, 379 s for the q-cells). They depend strongly on the load of the computer. No run times were recorded for `tau.py`.

## SHA-256

| File | SHA-256 |
|---|---|
| [wcheck.py](wcheck.py) | `29e62f4d44e1e375e9023772f029878a66ff7fe4b0f44967d62d6aa6636cc56c` |
| [wcheck2.py](wcheck2.py) | `ad3dfd816d48e742cd86497ca69e88c415ce4d08db8f6aa06f3c0691a950cca1` |
| [tau.py](tau.py) | `efb38d54c0ea519936117178da8d1e1ee709a33e8128165341c743faf1d979aa` |
| [cover.py](cover.py) | `105e17c4140e2e12f0d6980e075c774e76989dce9ce91dcf4802b6ea8583b171` |
| [runall.sh](runall.sh) | `8303912788d7ca67f301075e6cb6b0f4c5e374a9b0e69b84d0afaa563cede8c9` |
| [runlow.sh](runlow.sh) | `c691b59faa0476e5bda7663e0a2c51cf0acc5448dc028275b25842806b41b428` |
| [out/p01.out](out/p01.out) | `2162b50dfd7d142921b74f3251354a1b962810248b4f108305d98a4d480c254b` |
| [out/p02.out](out/p02.out) | `79dd9bd6be63a23607e4db571c2cf5ee112ae69b0862dab01afb42f5a6ccb2a5` |
| [out/p03.out](out/p03.out) | `f735163a4d85f7c6d6123b1212427a978763eabed459825c83a37f63d2c67102` |
| [out/p04.out](out/p04.out) | `1282d041fa841126e1e562a2af2ac19b89978db088238bf8e1845aed602ff46c` |
| [out/p05.out](out/p05.out) | `c0f336fd2b2971defff89baf058e396f377cfe9905a166fb968ca0cc37c227f6` |
| [out/p06.out](out/p06.out) | `629234d6ebbb31d889ce5e05940c28a3a49cd25a37b49b66de0e3fe7bd7f1413` |
| [out/p07.out](out/p07.out) | `b6d1156f32705f8c67bf8d6fa7afe6ba22d1333e5df7e6c4f038d0d9e984f603` |
| [out/p08.out](out/p08.out) | `eb4c55d8c220e9ea4f3ab0d859878e76c7e47c203b56d46aa33a992f2e8c614f` |
| [out/p09.out](out/p09.out) | `94a9012bf4186c468640c96ab19ccc676d7e074b1047fb59fe788037f48cafeb` |
| [out/p10.out](out/p10.out) | `d17e760b960bd9a4af445e3ecb12598189a190f28952c96409c5709085a36737` |
| [out/p11.out](out/p11.out) | `5b224f909c354b2821e01a8a0afd78914b6bdda51a859b098102e5de01501b3d` |
| [out/q01.out](out/q01.out) | `95fd6f10d3de649450a514b208d7bb62fd8c5921cb7d4265761c6568b74a827b` |
| [out/q02.out](out/q02.out) | `c68546892c9adec6616f7e2bd24a3cb26439b49c23eed527f19d1078a1bacd6b` |
| [out/q03.out](out/q03.out) | `6eb4be208f1407dce5b1f8ddbf5c3f70fd3a587f5899e3cf0468f6fd0a657128` |
| [out/tau_24.out](out/tau_24.out) | `d8355d19957bad41c4ac8daa8b0b76ca3e38b27514ee12a2caa16280eb7a174d` |
| [out/tau_control_half.out](out/tau_control_half.out) | `63e76377faa348cb194fa0cd57e62ee5acb7b8afa703e516cf246a3a363109ee` |
| [out/tau_235.out](out/tau_235.out) | `d1c5c147cfe69f03c944c09c60e340d2154da60866b0ba9c5faf6dc4194e132b` |
| [out/tau_2375.out](out/tau_2375.out) | `66b4a095dac1a355d3fd1f5024bb4b25bf6cad9eac77bbf18270826895fbdda0` |
| [out/tau_242.out](out/tau_242.out) | `347a57a9dd35471d02fca6b0ee6121f53706dee5e35640bce914783ee4163421` |
