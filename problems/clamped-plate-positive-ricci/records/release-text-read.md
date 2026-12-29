# PLATE release texts, outside read of 9a849a6 (Codex gpt-6.2-sol, low, 29 December 2026): HOLDS WITH FIXES

Saved from the reviewer's reply; the findings were not rechecked by the person saving them. 9a849a6 is a commit of the private working history.

1. Restore gain and gradient arguments used for n>=7, V>=.86: proof/roundAF-notes.md:5-6,21 cites omitted Lemmas AB1, AB2; roundAK-notes.md:8-10 states strengthened bounds underived. Include derivations from c248076 with notation; link from AF and AK. For the gradient bound as used: v=-u on {z<0}; testing -Δv = k_b + Λz_- - η against z_- gives lower bound (A+D+L-e)/2 - K sqrt(AD)/λ; then ||z_-|| <= sqrt(A)/λ, ∫|∇z_-|² <= A/λ, Cauchy-Schwarz.
2. Restore interfaces: roundT-notes.md:1-3 (a=sV, N=n+1, k=V+1-2cw; point to half-note §§2.4-2.5, 6); roundT:23 point to joints6.py; restore setup lines in roundO (definitions, volume convention), roundP (rho, ref to O), roundW (a,m,rho,V_T,T,nu, ref to O/P). Remove AQ from retained-route references in all-note.md:50,135.
3. half-note.md:313 use C2 900 as in reproduce.sh, require open 0 / COMPLETE (argument is a time allowance). PROOF-MAP.md:32: joins checks stored-log joins and first-root brackets; separate certificates run by fast, more, full commands. README.md:84: 1.0139 is from the extra AT range eps in [.14,.16], nu<=1/30; least margin in the required AT range is 1.2512. README.md:57: name a7658b73 as reviewed, c248076 as with the two fixes.
4. CHECKS.md:44: time splitting cannot explain the d-all difference (fixed slabs, d-all.py:8-17; d-box2.py:80-89 prints COMPLETE only on empty stack); cause unverified. m-all.py:14-29 can change counts by splitting and checks the tiling, so ALL COMPLETE from an empty log is sound.

Theorem, equality case and failed-read table match the notes. roundAT copied argument correct. 52 code files and 45 logs identical to c248076. Not done: certificate sweeps, numerical enclosures audit, cited papers, novelty.
