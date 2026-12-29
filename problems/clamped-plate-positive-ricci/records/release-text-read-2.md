# PLATE release re-check of 9a3754d (Codex gpt-6.2-sol, low, 29 December 2026): HOLDS WITH FIXES

Saved from the reviewer's reply, trimmed; the findings were not rechecked by the person saving them. 9a3754d is a commit of the private working history.

1. roundAB-notes.md:15, AK items 1-2, AN §1: the closing step needs <g,u*>^2 >= 1-A-C0 L/r, which does not follow with the stated L. Define J = 1-A-||g||^2 >= 0 and add rJ to L in AB and AK (line 16 has that slack). Projection bound: t = Λ*/Λ2, b = (Λ* w)_perp, g_perp orthogonal to the normalised cap mode; spectral gap and square term give (1-t)||b||^2/t + ||g_perp-b||^2 >= (1-t)||g_perp||^2, so C0 L/r >= J + ||g_perp||^2. Define M in the layer bounds as ∫g. AS loss/matrix code and corner code already use the resulting formulas.
2. roundAB-notes.md:27: ||v||^2_{L2(w0)} <= A is unjustified. Use λ||z_-||^2 <= ∫|∇z_-|^2 = ∫z_- v <= ∫z_- v_+ <= sqrt(A)||z_-||. State p>0 before dividing by A; A=0 gives p=0.
3. roundAB-notes.md:6: replace "Smooth Omega" and the pointwise boundary condition by the setting of optimal-note.md Theorem D (u in H^2_0, z in H^1_0, Λ=||f||^2>0, ∫f=0, ∫fδ=0; z_- in H^1_0(w0); weak Talenti for z_+ with source u_+ 1{z>0}). Distinguish I(s) from Imax on [V-p,V]. Label the quoted ||g||^2 = 1-Y^2 in section 3 as superseded by the mass accounting.
4. roundT-notes.md:25: joints6.py certifies the first root in each printed starting bracket; drop the inherited 4,350-box claim there. roundAK-notes.md:7: label ak-close.py a working-history sampler; point to AN, AS and the corner. README.md:58 (and the other description): scope the a7658b73..c248076 comparison to PLATE; the full repository diff has unrelated changes.

Everything else from the previous findings fixed; 151 checksums pass; no code or log changed. Not done: certificate sweeps, first-root checks, numerical enclosures, cited theorems, rest of proof, novelty.
