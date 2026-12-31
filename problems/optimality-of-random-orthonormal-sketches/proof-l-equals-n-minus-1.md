# Conjecture 7.1(c) fails over ℝ and ℂ, for every q, when n = r = ℓ + 1

*AI-written. Lean-verified, see [lean-c-d/REPORT.md](lean-c-d/REPORT.md). Not peer reviewed; novelty and priority are not established. It is a shorter and different argument from [proof.md](proof.md), for a sub-family of the cases treated there.*

**Statement.** Let K = ℝ (α = 1) or ℂ (α = 0), d = dim_ℝ K, q ≥ 0, ℓ > q + α and n = r = ℓ + 1. Put m = n − q, and β = ((r−ℓ)/(r−q))(1 + q/(ℓ−q−α)), the constant in Epperly–Webber, arXiv:2605.19096v2, Conjecture 7.1(c). There are a full-rank random embedding Ω, a measurable algorithm ALG and η > 0 such that E‖H − ALG(Ω, HΩ)‖_* ≤ (β − η)·tail_q(H) for every positive definite n × n matrix H. So the conjecture fails there. Example: K = ℝ, (n, ℓ, r, q) = (3, 2, 3, 0) with β = 1/3, and (4, 3, 4, 1) with β = 2/3.

**Embedding.** z is a standard Gaussian vector in Kⁿ and Ω = Ω(z) has ℓ columns spanning z^⊥: column j is conj(z₀)e_j − conj(z_j)e₀, for j = 1, …, ℓ. It has rank ℓ when z₀ ≠ 0, so almost surely.

**Algorithm.** Let M = Ω(Ω*HΩ)⁻¹Ω*, which depends only on (Ω, HΩ). Then ALG = N + c·g·(I − Π_Ω), with N the Nyström approximation, g = 1/tr M and a small constant c > 0.

**Exact error.** Write h = z*H⁻¹z. Since (H⁻¹ − H⁻¹zz*H⁻¹/h − M) kills HΩ and z, which together span Kⁿ, M = H⁻¹ − H⁻¹zz*H⁻¹/h. Hence H − N = H − HMH = zz*/h, and with H = I, I − Π_Ω = zz*/|z|². So the error is |s − cg| with s = |z|²/h.

**In eigenvalue coordinates.** Let l_i be the eigenvalues of H, the q largest first; the other m are the tail, with largest l_a and smallest l_b, and T = tail_q(H) is their sum. Let p_i be the squared moduli of the coordinates of z in the eigenbasis, S = Σp_i, P = Σ_tail p_i. Then s = S/Σ(p_i/l_i), and 1/g = Σ1/l_i − Σ(p_i/l_i²)/Σ(p_i/l_i).

1. l_b ≤ s.
2. l_b/n ≤ g ≤ l_a. The subtracted term in 1/g is an average of the 1/l_i, so it lies between 0 and 1/l_b. As m ≥ 2, 1/g ≥ 1/l_a; and 1/g ≤ n/l_b.
3. s + ½·((l_a − l_b)²/l_a)·w ≤ Σ_tail l_j A_j, where A_j = S p_j/P² and w = p_a p_b/P². Drop the top terms from the denominator of s, then use the Cauchy–Schwarz remainder (Σp_jl_j)(Σp_j/l_j) − P² = ½ΣΣ p_ip_j(l_i−l_j)²/(l_il_j) ≥ ½ p_ap_b(l_a−l_b)²/(l_al_b), Σ_tail p_j/l_j ≤ P/l_b and S ≥ P.

**Expectations.** The law of z in the eigenbasis does not depend on H. By symmetry all E A_j are equal, and their sum is E[S/P] = 1 + E[Σ_top p_i]·E[1/P] = 1 + qd/(md − 2), because the two blocks are independent and E[1/χ²_k] = 1/(k−2) for k ≥ 3. The condition ℓ > q + α says exactly that md ≥ 3. As qd/(md−2) = q/(ℓ−q−α), E A_j = β for each j. Let κ = E w, so 0 < κ ≤ 1. Take c = κ/8.

**Two cases.**
- *c·l_a ≤ l_b.* Then s ≥ c·g, so the error is s − cg ≤ Σ l_jA_j − c·l_b/n. Its mean is at most βT − c·l_b/n ≤ βT − c²l_a/n ≤ (β − c²/(nm))T.
- *l_b ≤ c·l_a.* The error is at most s + c·l_a, and l_a − l_b ≥ (1−c)l_a. Its mean is at most βT + c·l_a − ½(1−c)²κ·l_a ≤ βT − κl_a/8 ≤ (β − κ/(8m))T, using (1−c)² ≥ 49/64.

Take η = min(c²/(nm), κ/(8m)), and no more than β. ∎

**What this does not cover.** The other false cases claimed in proof.md (r < n, or r > ℓ + 1), the true cases of (c), and part (d).
