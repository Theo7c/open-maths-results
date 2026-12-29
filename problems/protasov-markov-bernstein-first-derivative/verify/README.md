# The n = 3 certificates

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

**Second version (29 December 2026), without the trust assumption:** [cert_torus_taylor.py](cert_torus_taylor.py), described in [../CERT-TAYLOR.md](../CERT-TAYLOR.md). It needs Python with numpy and mpmath:

    python cert_torus_taylor.py run --limit 540

The recorded runs took about 25 s. An uninterrupted run that prints `CERTIFIED (interval arithmetic)`, with Python's assertions on, proves what CERT-TAYLOR.md says, given its trust list. The rest of this page, up to the table, is about the first version.

Both programs now refuse to run with Python assertions disabled. The published hashes and run logs in the certificate notes describe the versions before this guard. Start with a fresh state file because the code hash changes.

[cert_torus_iv.py](cert_torus_iv.py) is the first version with this guard. It needs Python with numpy and mpmath:

    python cert_torus_iv.py run --limit 540

The recorded runs took about 8 s. A run proves what [../CERT-IVb.md](../CERT-IVb.md) section 1 says only if it prints `CERTIFIED (interval arithmetic)`, and **only under the trust assumption** of its section 5. `smoke` and `TIME LIMIT` outputs prove nothing. The program's header names CERT-IV.md (read CERT-IVb.md) and a test file, test_iv.py, which is not included.

| File | What it is |
|---|---|
| [cert_run_1.txt](cert_run_1.txt) | First run, mpmath 1.4.1, started 16:33:52 UTC, 28 December 2026 |
| [cert_run_2.txt](cert_run_2.txt) | Second run, mpmath 1.3.0, started 16:35:56 UTC; excerpt that also holds the floating-point constant checks cited in NOTE7b |
| [taylor_run_1.txt](taylor_run_1.txt), [taylor_run_2.txt](taylor_run_2.txt) | Runs of the second version, mpmath 1.3.0 and 1.4.1, 29 December 2026 |
| [test_taylor.py](test_taylor.py), [taylor_test_log.txt](taylor_test_log.txt) | Cross-check of its exp, sin, cos and pi against the Arb library (needs python-flint), and the log |

The first program was not rerun for this page.
