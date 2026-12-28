# Full rerun, 28 December 2026

The supplied programs were run again from scratch on a second computer (Linux, Python 3.14.4, numpy 2.5.5, mpmath 1.4.1), as two parallel jobs.
This is a **reproduction**: the same programs on another machine. It is not an independent implementation, so a mistake in the programs themselves would not show up here.

Started 16:22:10 UTC, finished 16:24:46 UTC. 29 box runs, then `run_schur.py`, `run_tail.py` and `check_logs.py`. Every log in `logs/`, and `run_tail.log.txt`, was reproduced exactly, apart from running times.

Output of `check_logs.py`:

```
('F', 'I') covers (0.0, 1.5707963267948968) in 6 shards, all LEFT 0
('F', 'IIA') covers (0.5, 1.5707963267948968) in 5 shards, all LEFT 0
('F', 'IIB') covers (0.0, 0.5) in 1 shards, all LEFT 0
('F', 'IICa') covers (0.0, 0.7) in 1 shards, all LEFT 0
('F', 'IICn') covers (0.0, 0.7) in 1 shards, all LEFT 0
('H', 'I') covers (0.0, 1.5707963267948968) in 7 shards, all LEFT 0
('H', 'IIA') covers (0.5, 1.5707963267948968) in 6 shards, all LEFT 0
('H', 'IIB') covers (0.0, 1.2) in 1 shards, all LEFT 0
('H', 'IICa') covers (0.0, 0.7) in 1 shards, all LEFT 0
schur P2,P3 LEFT 0; tail OK; ALL PIECES PROVED
boxes certified 1297338
```

SHA-256 of the programs as run:

| Program | SHA-256 |
|---|---|
| `audit.py` | `46c1f5915e001a083c871828bd37854b26b87cd1e15f8a57f8ab7bf5ba331f31` |
| `baseline.py` | `af92c311870af1f02927633a63f0164d90d13f066d2bc266095f31346baec3f9` |
| `bnb.py` | `668ff226d1ccf6050979a0b89277b39f42e49e91ec768c924f0560f86b225a60` |
| `check_formula.py` | `3896bd2837b1a360dccd263e2881cd2f8c8d57aab227cecf475e3e1854b0d73c` |
| `check_logs.py` | `23e4ca03a03a0a825b6d212b29943b3971a92dd3547e121a1cf5e7196091ada5` |
| `ffun.py` | `13f19bb5ea2b32b0c2bd8958dfe47573ed7d4f747de0fa2e68432fcea83cbbe9` |
| `ivjet.py` | `16b848d4cd33d8a44d2f1c1618ae9c51217275e7607dde22a3f29b3ea8789bbe` |
| `plan_boxes.py` | `decf5b0774c0547238a51bcff374ad8ed19b2173b1ebcbce98ed4080fcc05b18` |
| `run_schur.py` | `6b5c4bdf07cf606372f8220e6624df0846eb2d219eca408c97a762d6b02eb6c5` |
| `run_shard.py` | `908300b76924ed067a4399b73a0dcf2913391a366c62152165d3933f5f28e9ae` |
| `run_tail.py` | `7c76ae2ab5fa49fd80380da83b4bd06db5d07cea96ab1770145dadd981f3420a` |
| `schur.py` | `6f26d2b2b0d542746fb66a302077e90906fdceeae30db9e484332e827eceaf4b` |
| `test_ffun.py` | `8b614d6512e39bdabb388e5750cea58be1ebb513cf968dc1f495e23dfa2f3dbd` |

All are identical to the files here except `audit.py`, a self-test that is not part of the proof. One line of it was changed after this run, so that it works with current numpy; the changed file was then run and passed, with the same results as `audit.txt` except in its time-limited part D. That part is a negative control, which must fail to certify, and did.
