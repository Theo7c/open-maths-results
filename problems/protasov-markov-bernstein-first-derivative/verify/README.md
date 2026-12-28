# The n = 3 certificate

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

[cert_torus_iv.py](cert_torus_iv.py) is byte-identical to the reviewed program. It needs Python with numpy and mpmath:

    python cert_torus_iv.py run --limit 540

The recorded runs took about 8 s. A run proves what [../CERT-IVb.md](../CERT-IVb.md) section 1 says only if it prints `CERTIFIED (interval arithmetic)`, and **only under the trust assumption** of its section 5. `smoke` and `TIME LIMIT` outputs prove nothing. The program's header names CERT-IV.md (read CERT-IVb.md) and a test file, test_iv.py, which is not included.

| File | What it is |
|---|---|
| [cert_run_1.txt](cert_run_1.txt) | First run, mpmath 1.4.1, started 16:33:52 UTC, 28 December 2026 |
| [cert_run_2.txt](cert_run_2.txt) | Second run, mpmath 1.3.0, started 16:35:56 UTC; excerpt that also holds the floating-point constant checks cited in NOTE7b |

The program was not rerun for this page.
