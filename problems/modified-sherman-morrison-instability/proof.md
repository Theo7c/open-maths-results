# Instability of the modified Sherman-Morrison algorithm: statements and proofs

**Main result: Theorem D (section 6).** MSM with GEPP is neither forward nor backward stable, whatever the order of back substitution, and whether or not Steps 7 and 8 are fused into one multiply-add (corollary there). Theorems A to C came first and are kept.

*Candidate. AI-written and AI-reviewed; not peer reviewed, novelty not established. Theorem D and its corollary also have a [Lean proof](lean/README.md); Theorems A to C do not. Status of each theorem: [provenance](PROVENANCE.md).*

Source for all definitions: [arXiv:2609.12266v1](https://arxiv.org/abs/2609.12266v1).

## 1. Definitions

e = ε_M is the unit roundoff, B = A + uv^T is nonsingular, x* is the exact solution of Bx = b, and norms are 2-norms.

**MSM (Algorithm 3 in the arXiv HTML version, Algorithm 3.2 in the PDF).** (1) Solve Ay = b. (2) Solve Az = u. (3) α = v^T y, β = 1 + v^T z, θ = α/β. (4) d = b - uθ. (5) Solve Aw = d. (6) θ₁ = (v^T w - θ)/β. (7) p = zθ₁. (8) Output x = w - p.

**Solver model (3)** (eq. (3) in the arXiv HTML version, (1.3) in the PDF; equation numbers below are those of the HTML version), applied to the three solves as in the paper's (48), (49), (56)-(57):

    (A + Δ₁A) ŷ = b + Δ₁b,   (A + Δ₂A) ẑ = u + Δ₁u,   (A + Δ₃A) ŵ = d̂ + Δd,

with each matrix perturbation at most c_s e ||A||, and each vector perturbation at most c_s e times the norm of its right-hand side.

**Errors.** With r = b - Bx̂:

- ω(x̂) = ||r|| / (||B|| ||x̂|| + ||b||), eq. (23);
- ω_s(x̂) = ||r|| / ((||A|| + ||u|| ||v||) ||x̂|| + ||b||). This is ours, not the paper's. Since ||B|| <= ||A|| + ||u|| ||v||, ω >= ω_s, so a lower bound for ω_s is the stronger statement.

*Backward stable:* ω(x̂) = O(e). *Forward stable:* ||x̂ - x*|| / ||x*|| = O(e κ(B)). Both are as in section 4.3 of the paper.

---

## 2. Theorem A: model (3) does not imply stability

**Theorem A.** Fix a in (1/3, 2/5]. For 0 < e < 2^-10 put h = e^a and

    A = diag(1, h, h),   u = e₂,   v = e₃,   b = (0, 1, h)^T.

Take c_s = 1, Δ₁A = Δ₃A = e·e₃e₂^T, Δ₂A = 0, all vector perturbations 0, and Steps 3, 4, 6, 7, 8 exact. This is allowed by model (3). Then x* = e₃, β = 1, e κ(B) <= 2e^(1-2a) -> 0, and MSM returns

    x̂ = (0, e²h^-5, 1 - e²h^-4)^T,   r = (0, 0, e²h^-3)^T.

Hence, as e -> 0,

- ω(x̂) >= ω_s(x̂) >= e^(1-3a) · e / (3√2), so ω(x̂)/e -> infinity;
- (||x̂ - x*|| / ||x*||) / (e κ(B)) >= (1/2) e^(1-3a) -> infinity.

**Consequence.** No proof of backward or forward stability of MSM, valid for all A, u, v, b, can use model (3) alone as its information about the solver.

**Scope.** Δ₁A = Δ₃A ≠ Δ₂A. The perturbations are chosen by us. Theorem A does not show that one real solver produces them.

**Proof.** *Norms.* B has first diagonal entry 1 and the block [[h, 1], [0, h]]. That block has singular values σ± = (√(1+4h²) ± 1)/2: their product is h² and the sum of their squares is 1 + 2h². Here h < 2^(-10/3) < 0.1. So ||B|| = σ₊ lies in (1, 1+h²), σ₋ = 2h²/(√(1+4h²)+1) lies in (h²/2, h²), and κ(B) = σ₊²/h² lies in (h^-2, 2h^-2). Also ||A|| = ||u|| = ||v|| = 1, ||b|| = √(1+h²) < √2, and Be₃ = b. Each matrix perturbation has norm 0 or e = e||A||.

*Trace.* A + Δ₁A is lower triangular with diagonal (1, h, h) and entry e in position (3,2).

1. ŷ = (0, h^-1, 1 - eh^-2).
2. ẑ = (0, h^-1, 0).
3. α̂ = 1 - eh^-2, β̂ = 1, θ̂ = 1 - eh^-2.
4. d̂ = (0, eh^-2, h).
5. ŵ = (0, eh^-3, 1 - e²h^-4).
6. θ̂₁ = eh^-2 - e²h^-4.
7. p̂ = (0, eh^-3 - e²h^-5, 0).
8. x̂ = (0, e²h^-5, 1 - e²h^-4).

*Residual.* r₁ = 0; r₂ = 1 - (e²h^-4 + 1 - e²h^-4) = 0; r₃ = h - h(1 - e²h^-4) = e²h^-3.

*Ratios.* e²h^-5 = e^(2-5a) is in (0, 1] and e²h^-4 = e^(2-4a) is in (0, 1), so ||x̂|| <= √2 and the denominator of ω_s is at most 2√2 + √2 = 3√2. The second component of x̂ - x* is e^(2-5a) and ||x*|| = 1; divide by e κ(B) <= 2e^(1-2a). QED

At a = 2/5 the relative forward error exceeds 1, while e κ(B) <= 2e^(1/5).

---

## 3. Arithmetic and solver for Theorems B, C and D

- IEEE 754 binary arithmetic with p-bit significands, p >= 20, e = 2^-p, round-to-nearest-even (fl), no overflow or underflow. In [2^m, 2^(m+1)) floats are spaced 2^(m+1-p).
- One GEPP factorisation P̂A = L̂Û is reused for all three solves: forward substitution, then back substitution in one of these orders.

Row-oriented (Theorem B):

    for i = n down to 1:
        s = c[i]
        for j = i+1 to n:  s = fl(s - fl(U[i,j]*x[j]))
        x[i] = fl(s / U[i,i])

Column-oriented (Theorem C):

    x = c
    for j = n down to 1:
        x[j] = fl(x[j] / U[j,j])
        for i = 1 to j-1:  x[i] = fl(x[i] - fl(U[i,j]*x[j]))

- Steps 3, 4, 6, 7, 8 use the same arithmetic. **p̂ = fl(ẑ θ̂₁) is rounded and stored before the subtraction in Step 8.** Without this (a fused multiply-add joining Steps 7 and 8) the traces of Theorems B and C do not apply, and nothing is claimed for them; for Theorem D the corollary in section 6 covers it. Fused operations elsewhere change nothing: products in the solves, in α and in β are exact, and in Step 4 components 1, 3 and 4 have exact products while component 2 is subtracted from 0. Only fusing Steps 7 and 8 changes the traces. (This detail is for B and C. In D the products in the solves and in Steps 3 and 6 are exact too, and fusing in Step 4 only changes g within the same bound.)

**Parameters for Theorems B and C.** k is an integer with p/3 < k <= 2p/5 (one exists since p/15 > 1), and

    h = 2^-k,   m = 2^(2k-p) = e h^-2,   δ = 3·2^(k-p-2) = (3/4) e h^-1 = (3/4) m h,
    R = e² h^-3 = 2^(3k-2p),   U = 2R.

U is the spacing of floats in [2^(3k-p), 2^(3k-p+1)); note 2^(3k-p) = m/h. Then k >= 7, 3k - p >= 1, p - 2k >= 4, and so

- h <= 2^-7, m <= 1/16, δ < 2^-11, e/m = 2^-2k <= 2^-14;
- m²/e = 2^(4k-p) >= 2^8, so e <= m²/256;
- m²/h = 2^(5k-2p) <= 1, and (m²/h)/h = 2^(2(3k-p)) >= 4;
- he/R = 2^(p-4k) <= 2^-8 < 0.01.

---

The column order is that of reference BLAS `dtrsv` and `dtrsm` (upper, no transpose); LAPACK `dgetrs` calls `dtrsm` (TRANS = 'N'; read in the Reference-LAPACK source, master branch, on 28 December 2026). Optimised libraries may use another order.

## 4. Theorem B: GEPP with row-oriented back substitution

**Theorem B.** In the setting of section 3 with row-oriented back substitution, let

    A = [ h 1 1 ]     u = (0, δ, 1)^T,   v = (1, 0, 0)^T,   b = (h-δ, 0, 1)^T.
        [ 0 1 1 ]
        [ 0 0 h ],

Every entry is a p-bit float, x* = (1, -δ, 0)^T, the exact β is 1 - (3/4)m in (3/4, 1), and e κ(B) <= 20m = 20·2^(2k-p) <= 20·2^(-p/5). MSM returns x̂ with

- ω(x̂) >= ω_s(x̂) > (1/5)·2^(3k-p) e;
- ||x̂ - x*|| / ||x*|| > (1/2)·2^(5k-2p);
- (||x̂ - x*|| / ||x*||) / (e κ(B)) > (1/40)·2^(3k-p).

With k = floor(2p/5), 3k - p >= p/5 - 12/5. So as p -> infinity both ω_s(x̂)/e and the ratio in the third line are unbounded, while e κ(B) -> 0: MSM with this solver is neither backward nor forward stable. In binary64 with k = 21, ω_s(x̂) > 204 e.

**Proof.**

*Exact data.* h - δ = 2^(k-p-2)(2^(p+2-2k) - 3) is a float in (h/2, h). B = [[h,1,1],[δ,1,1],[1,0,h]] and Bx* = b. Also

    A^-1 = [ 1/h  -1/h    0  ]
           [  0     1   -1/h ]
           [  0     0    1/h ],

so A^-1 u = (-(3/4)m, δ - 1/h, 1/h) and β = 1 - (3/4)m. Norms: ||A|| < √5, ||u|| < 1.01, ||v|| = 1, so ||A|| + ||u|| ||v|| < 4; ||b|| < 1.5; ||x*|| < 1.01. Since ||A^-1|| <= 3/h, ||A^-1 u|| < 2/h and ||v^T A^-1|| = √2/h, the Sherman-Morrison formula gives ||B^-1|| <= 3/h + (2√2/h²)/(3/4) < 5/h². So κ(B) <= 20/h².

*Factorisation.* In each pivot column the only nonzero candidate is the diagonal one. So P̂ = L̂ = I and Û = A exactly. All products by U[i,j] = 1 and divisions by powers of two are exact.

*Step 1.* ŷ₃ = 2^k, ŷ₂ = -2^k. Row 1: fl(h - δ + 2^k) = 2^k + h, because 2^k + h is a float in (2^k, 2^(k+1)), where the spacing is 2^(k+1-p), and δ is 3/8 of that spacing. Then subtracting 2^k gives h, and ŷ₁ = 1.

*Step 2.* ẑ₃ = 2^k. ẑ₂ = fl(-2^k + δ) = -2^k + 2^(k-p), because just inside -2^k the spacing is 2^(k-p) and δ is 3/4 of it. Row 1: 2^k - 2^(k-p), then -2^(k-p), then ẑ₁ = -m, all exact.

*Step 3.* α̂ = 1, β̂ = 1 - m (exact). θ̂ = fl(1/(1-m)) =: 1 + s, where |s - m/(1-m)| <= e, s is a multiple of 2^(1-p), and m + m²/2 < s < 1.07m.

*Step 4.* d̂₁ = h - δ. d̂₃ = fl(1 - θ̂) = -s (Sterbenz). d̂₂ = -fl(δ(1+s)) = -δ(1+s) - g with |g| <= 2^(k-2p)/2 = h²R/2 < 0.01R.

*Step 5.* ŵ₃ = -s/h, with s/h in (2^(3k-p), 1.07·2^(3k-p)). Next ŵ₂ = fl((s/h - δ) - (δs + g)).
- s/h and δ are multiples of U, since p - 2k >= 4 and p - 2k - 3 >= 1.
- s/h - δ lies in (2^(3k-p), 2^(3k-p+1)), since s/h > m/h + m²/(2h) and m²/(2h) > δ.
- 0 < δs + g < 0.8025R + 0.01R < U/2. (Positivity: δs > δm = 0.75R > |g|.)

So ŵ₂ = s/h - δ. Row 1: fl(h - δ - ŵ₂) = h - s/h (a multiple of U of size below 2^(3k-p+1), hence exact); then adding s/h gives h, and ŵ₁ = 1.

*Step 6.* fl(1 - θ̂) = -s (Sterbenz), so θ̂₁ = -(s/(1-m))(1 + ρ), |ρ| <= e. From the bounds on s, m(1+m) < |θ̂₁| < 1.2m.

*Step 7.* Put q = |θ̂₁|/h, a float in (2^(3k-p), 1.2·2^(3k-p)). Then p̂₃ = -q exactly. p̂₂ = fl(q - eq), and U/2 < eq < 0.6U. Since q is a multiple of U strictly above 2^(3k-p), q - U is still in the closed binade, so p̂₂ = q - U. Hence **p̂₂ + p̂₃ = -U = -2R exactly**. Also p̂₁ = fl(m|θ̂₁|) lies in (m², 1.21m²).

*Step 8.* x̂₁ = 1 - p̂₁ + ρ', |ρ'| <= e. ŵ₂, p̂₂ have the same sign and are within a factor 2, and so are ŵ₃, p̂₃; by Sterbenz both differences are exact. So x̂₂ + x̂₃ = (ŵ₂ + ŵ₃) - (p̂₂ + p̂₃) = -δ + 2R.

*Size of x̂.* |x̂₃| = (|θ̂₁| - s)/h = s(m + ρ)/((1-m)h) lies in [0.99, 1.2]·m²/h, so it is at most 1.2. Then |x̂₂| < 1.3, |x̂₁| <= 1 and ||x̂|| < 2.1.

*Residual.*
- r₁ = (h - δ) - (h x̂₁ + x̂₂ + x̂₃) = h p̂₁ - 2R - hρ', and h m² = R, so r₁ is in (-1.01, -0.78)R.
- r₂ = -(δ x̂₁ + x̂₂ + x̂₃) = -2R + δ p̂₁ - δρ', which is in (-2.07, -1.93)R.

So ||r|| > 2R. The denominator of ω_s is below 4·2.1 + 1.5 < 10, and R = 2^(3k-p) e.

*Forward error.* x*₃ = 0, so the relative error is at least |x̂₃|/1.01 >= (0.99/1.01) m²/h > (1/2)·2^(5k-2p). Divide by e κ(B) <= 20·2^(2k-p). QED

---

## 5. Theorem C (candidate): GEPP with column-oriented back substitution

**Theorem C.** In the setting of section 3 with column-oriented back substitution, let

    A = [ h 1 -1 -1 ]     u = (0, δ, 1, -2)^T,   v = (1, 0, 0, 0)^T,
        [ 0 1  1  0 ]     b = (h-δ, 0, 1, -2)^T.
        [ 0 0  h  0 ]
        [ 0 0  0  h ],

Every entry is a p-bit float, x* = (1, -δ, 0, 0)^T, and the exact β is 1 - (3/4)m in (3/4, 1). MSM returns x̂ with

    ω(x̂) >= ω_s(x̂) > (2/17)·2^(3k-p) e.

With k = floor(2p/5) this divided by e is unbounded as p -> infinity: MSM with this solver is not backward stable. In binary64 with k = 21, ω_s(x̂) > 120 e. In binary32 the bound is below e and shows nothing.

**This family does not decide forward stability for this order; Theorem D does (it fails).** Here κ(B) is of exact order h^-3, so e κ(B) is of order 2^(3k-p) and tends to infinity with k = floor(2p/5). This family therefore does not refute forward stability, nor backward stability restricted to e κ(B) < 1. Theorem D gives a column-oriented example with e κ(B) -> 0.

**Proof.**

*Exact data.* B = [[h,1,-1,-1],[δ,1,1,0],[1,0,h,0],[-2,0,0,h]] and Bx* = b. Also

    A^-1 = [ 1/h  -1/h  2/h²  1/h² ]
           [  0     1   -1/h    0  ]
           [  0     0    1/h    0  ]
           [  0     0     0    1/h ],

so A^-1 u = (-(3/4)m, δ - 1/h, 1/h, -2/h). Norms: ||A|| <= √(5+3h²) < 2.24, ||u|| < 2.24, ||v|| = 1, ||b|| < 2.24, so ||A|| + ||u|| ||v|| < 4.48.

*Factorisation.* As before P̂ = L̂ = I and Û = A exactly, and all products by U[i,j] in {0, ±1} and divisions by powers of two are exact. Below, "t" is the running value of component 1.

*Step 1.* ŷ₄ = -2^(k+1), and t = fl(h - δ - 2^(k+1)) = -2^(k+1) + h: this is a float (p - 1 - 2k >= 3), the spacing there is 2^(k+1-p), and δ is 3/8 of it. ŷ₃ = 2^k; component 2 becomes -2^k; t = -2^k + h, exact. ŷ₂ = -2^k; t = h. ŷ₁ = 1.

*Step 2.* ẑ₄ = -2^(k+1), t = -2^(k+1). ẑ₃ = 2^k; ẑ₂ = fl(δ - 2^k) = -2^k + 2^(k-p), as in Theorem B; t = -2^k. Then t = -2^k - ẑ₂ = -2^(k-p), and ẑ₁ = -m.

*Step 3.* α̂ = 1, β̂ = 1 - m, θ̂ = 1 + s, with the same s and bounds as in Theorem B.

*Step 4.* d̂₁ = h - δ; d̂₂ = -δ(1+s) - g with |g| <= h²R/2 < 0.001R; d̂₃ = -s; d̂₄ = fl(-2 + 2θ̂) = 2s (Sterbenz).

*Step 5.*
- ŵ₄ = 2s/h. t = fl(2s/h + h - δ) = 2s/h + h - δ: all three terms are multiples of 2U (this uses p - 2k - 4 >= 0 for δ), and the sum lies in (2^(3k-p+1), 2^(3k-p+2)), where the spacing is 2U.
- ŵ₃ = -s/h. Component 2: fl((s/h - δ) - (δs + g)) = s/h - δ, as in Theorem B. t = s/h + h - δ, a multiple of U in (2^(3k-p), 2^(3k-p+1)), hence exact.
- ŵ₂ = s/h - δ. t = h, exact. ŵ₁ = 1.

*Steps 6 and 7.* As in Theorem B: m(1+m) < |θ̂₁| < 1.2m; p̂₃ = -q, p̂₂ = q - U, p̂₁ in (m², 1.21m²). Also p̂₄ = 2q exactly.

*Step 8.* x̂₁ = 1 - p̂₁ + ρ', |ρ'| <= e. The other three differences are exact by Sterbenz. So x̂₄ = 2s/h - 2q = -2x̂₃, and x̂₂ + x̂₃ = -δ + 2R.

*Size of x̂.* |x̂₃| < 1.15 m²/h <= 1.15, |x̂₄| < 2.3, |x̂₂| < 1.16, |x̂₁| <= 1, so ||x̂|| < 3.

*Residual.* Since x̂₂ - x̂₃ - x̂₄ = x̂₂ + x̂₃:
- r₁ = (h - δ) - (h x̂₁ + x̂₂ - x̂₃ - x̂₄) = h p̂₁ - 2R - hρ', in (-1.01, -0.78)R;
- r₂ = -(δ x̂₁ + x̂₂ + x̂₃) = -2R + δ p̂₁ - δρ', in (-2.07, -1.93)R.

So ||r|| > 2R. The denominator of ω_s is below 4.48·3 + 2.24 = 15.68 < 17. QED

*Order of κ(B).* The (2,4) entry of B^-1 is (1/h - δ)h^-2/β, which is of order h^-3; the upper bound of the same order follows from the Sherman-Morrison formula, since ||A^-1|| and ||v^T A^-1|| are O(h^-2) and ||A^-1 u|| is O(h^-1).

*The two families are not interchangeable.* With row-oriented back substitution the 4x4 family meets an exact tie in Step 2, which rounds to even and gives ẑ₁ = 0, so the trace above does not apply. With column-oriented back substitution the 3x3 family returned an essentially exact answer in binary64.

---

## 6. Theorem D (candidate): GEPP with back substitution in any order

This section uses its own δ, U, u, v and b. The solver and arithmetic are those of section 3 (one reused GEPP factorisation, round-to-nearest-even, **p̂ rounded and stored before Step 8**), except that each row sum c_i - Σ U[i,j]x_j of back substitution may be added up in any order. This covers both loops printed in section 3 and dot-product-first variants.

**Theorem D.** Let p >= 20 and let k be an integer with p/3 < k <= 2p/5. Put

    h = 2^-k,  K = 2^k,  σ = 2^(k-p) = eK,  m = 2^(2k-p) = e h^-2 = σ/h,  δ = (5/8)σ,

    A = [ h 1 1 ]     u = (0, δ, 1)^T,   v = (3, 0, 0)^T,   b = (h, 3δ, 3)^T.
        [ 0 1 1 ]
        [ 0 0 h ],

All entries are p-bit floats, x* = e₁ exactly, and e κ₂(B) < 30 m = 30·2^(2k-p) <= 30·2^(-p/5). MSM, with the row sums of back substitution evaluated in any order (column, row, or dot product first), returns x̂ with

- **(i)** ||x̂ - x*|| / ||x*|| > 26·2^(5k-2p);
- **(ii)** (||x̂ - x*|| / ||x*||) / (e κ₂(B)) > (26/30)·2^(3k-p);
- **(iii)** ω(x̂) >= ω_s(x̂) > (1/23)·2^(3k-p) e.

With k = floor(2p/5), 3k - p >= p/5 - 12/5 -> infinity while e κ₂(B) -> 0. **So MSM with this solver is neither forward nor backward stable. PROVED.**

**Steps 7 and 8.** The theorem assumes that p̂ = fl(ẑ θ̂₁) is rounded and stored before Step 8. If x = w - zθ₁ is computed with one fused multiply-add, the corollary after the proof gives (i) and (ii) unchanged and (iii) with 1/67 in place of 1/23.

At k = 2p/5 (p a multiple of 5) the normwise relative error exceeds 26 for every such p, although the first component of x̂ stays accurate. For large p, B is well conditioned relative to the precision, since e κ₂(B) < 30·2^(-p/5). For small p it is not: at p = 20, k = 8, e κ_F(B), an upper bound for e κ₂(B), is about 1.5.

**Solver assumption (3) holds with c_s = 1 (PROVED).** GEPP does nothing wrong here: L = I, U = A, so there is no element growth. From the traces of Steps 1, 2 and 5, the exact residuals of the three computed solutions are

    b - Aŷ = (0, 3δ, 0),     u - Aẑ = (0, δ - σ, 0),     d̂ - Aŵ = (0, -(δt + g), 0),

of size (15/8)eK, (3/8)eK and less than 7meK. Also ||A|| >= 2 (its last two columns contain a 2x2 block of ones), ||ŷ|| > 4K, ||ẑ|| > K and ||ŵ|| > √2·9mK > 12mK. So each residual ρ is at most 0.3 e ||A|| ||s||, where s is the computed solution. With ΔA = ρ s^T / ||s||², (A + ΔA)s equals the right-hand side exactly and ||ΔA|| <= 0.3 e ||A||. That is (3) with zero right-hand-side perturbations. A does approach a singular matrix as h -> 0, but slowly compared with the precision: κ₂(A) < 6.1/h, so e κ₂(A) < 6.1·2^(k-p) -> 0.

**Proof.**

**Parameters.** From p >= 20 and p/3 < k <= 2p/5: p - 2k >= 4, so m <= 1/16; k >= 7; 3k - p >= 1; so 4k - p >= 8. Hence e/m = 2^-2k <= 2^-14, e/m² = 2^(p-4k) <= 2^-8, and h/(mK) = 2^(p-4k) <= 2^-8. Put

    U = 16 mσ,   R = h m² = mσ = e² h^-3 = 2^(3k-2p),   X = m² K = 2^(5k-2p) <= 1.   So U = 16R.

U is the spacing of floats in [8mK, 16mK). Also h/U = 2^(2p-4k-4) >= 2^4 is a power of two, so h is a multiple of U.

**Exact data.** B = [[h,1,1],[3δ,1,1],[3,0,h]], so Be₁ = b. Next

    A^-1 = [ 1/h  -1/h    0  ]
           [  0     1   -1/h ]
           [  0     0    1/h ],

A^-1 u = (-(5/8)m, δ - K, K) and β = 1 - (15/8)m >= 113/128. ||A^-1|| <= 3/h, ||A^-1 u|| < 1.5/h, ||v^T A^-1|| = 3√2/h. By the Sherman-Morrison formula ||B^-1|| <= 3/h + (1.5·3√2·128/113)/h² < 7.3/h² (using 3h <= 3/128). ||B|| <= ||B||_F < 3.7. So κ₂(B) < 30/h².

**Factorisation.** The only nonzero pivot candidate in each column is the diagonal entry, so P̂ = L̂ = I, Û = A, with no error. All products with Û and all divisions by its diagonal are exact. Rounding happens only in sums.

**Step 1.** ŷ₃ = 3K. ŷ₂ = fl(3δ - 3K) = -3K: the spacing in [2K, 4K) is 4σ and 3δ = (15/8)σ < 2σ. Row 1 sums {h, 3K, -3K}. The only inexact candidates are 3K ± h, which are floats since h/(4σ) = 2^(p-2k-2) is an integer. So in every order the sum is h, and ŷ₁ = 1.

**Step 2.** ẑ₃ = K. ẑ₂ = fl(δ - K) = -(K - σ): just below K the spacing is σ, and K - (5/8)σ is nearer K - σ than K. Row 1 sums {0, K - σ, -K}: every partial sum is a float, the total is -σ, and ẑ₁ = -m.

**Step 3.** α̂ = 3. β̂ = 1 - 3m exactly (a multiple of e in (1/2, 1)). θ̂ = fl(3/(1-3m)) =: 3 + t. Since 3/(1-3m) = 3 + 9m/(1-3m) and the spacing in [2,4) is 4e, |t - 9m/(1-3m)| <= 2e. As 9m/(1-3m) >= 9m + 27m², 27m² > 2e and 1 - 3m >= 13/16,

    9m < t < 11.1m.

**Step 4.** d̂₁ = h. d̂₃ = fl(3 - θ̂) = -t (Sterbenz). δθ̂ = 3δ + δt lies in (1.8σ, 2.4σ), so fl(δθ̂) = 3δ + δt + g with |g| <= 2eσ, and by Sterbenz d̂₂ = -(δt + g). Here δt < 6.94 mσ, so 0 < δt + g < 7mσ < U/2.

**Step 5.** ŵ₃ = -tK, and tK is a float in (9mK, 11.1mK), so a multiple of U. ŵ₂ = fl(tK - (δt + g)) = tK, since the exact value stays in [8mK, 16mK) and is within U/2 of the float tK. Row 1 sums {h, -tK, tK}: tK ± h are multiples of U in the same binade, hence floats. So in every order the sum is h, and ŵ₁ = 1.

**Step 6.** fl(3ŵ₁) = 3 and fl(3 - θ̂) = -t, so θ̂₁ = -T with T(1 - 3m) = t(1 + ρ), |ρ| <= e. Therefore

    9m < T < 13.7m,     T - t = 3mT + tρ,     26m² < T - t < 41.2m².      (*)

(Lower bound: 27m² - 11.1me; upper bound: 41.1m² + 11.1me. Also T > t(1 - e)(1 + 3m) > t > 9m, which the lower bound uses.)

**Step 7.** p̂₃ = -TK, a multiple of U in (9mK, 13.7mK) in size. p̂₁ = mT exactly. p̂₂ = fl(TK - Tσ), and U/2 = 8mσ < 9mσ < Tσ < 13.7mσ < U, so p̂₂ = TK - U (this is still at least 8mK). *With p̂ stored, the error left in x̂₂ + x̂₃ is this U: the exact product is TK - Tσ, where Tσ comes from the rounding of ẑ₂ in Step 2, and rounding the product turns Tσ into U. Without the rounding here, Tσ itself is left; see the corollary.*

**Step 8.** x̂₁ = 1 - mT + ρ', |ρ'| <= e. By Sterbenz the other two differences are exact:

    x̂₃ = (T - t)K,     x̂₂ = U - (T - t)K,     x̂₂ + x̂₃ = U.

**Forward error.** x*₃ = 0 and ||x*|| = 1, so by (*) the relative error is at least x̂₃ > 26 m² K. This is (i). Dividing by e κ₂(B) < 30m gives (ii), since mK = 2^(3k-p).

**Residual.** The second component is

    r₂ = 3δ(1 - x̂₁) - (x̂₂ + x̂₃) = (15/8)σ(mT - ρ') - 16R.

As mT < 13.7m² and m <= 1/16, the first term is below 1.62R. So |r₂| > 14R. Also X <= 1 and (*) give ||x̂|| <= 1 + √2·41.2X < 60, while ||A|| + ||u|| ||v|| < 5.3 and ||b|| < 3.2. So ω_s > 14R/(5.3·60 + 3.2) > R/23, and R = 2^(3k-p) e. QED

**Corollary (Steps 7 and 8 fused).** In the setting of Theorem D, let Steps 7 and 8 be replaced by x̂_i = fl(ŵ_i - ẑ_i θ̂₁), each with a single rounding (a fused multiply-add). Then (i) and (ii) hold unchanged, and

- **(iii')** ω(x̂) >= ω_s(x̂) > (1/67)·2^(3k-p) e.

So this version of MSM is neither forward nor backward stable either. **PROVED.**

*Proof.* Steps 1 to 6 do not involve the fusion, so ẑ = (-m, -(K - σ), K), ŵ = (1, tK, -tK), θ̂₁ = -T and (*) are as above. The three components are:

- x̂₁ = fl(1 - mT) = 1 - mT + ρ' with |ρ'| <= e, as before (mT was exact there).
- x̂₃ = fl((T - t)K) = (T - t)K. This is exact: T and t are floats with t < T < 2t, so T - t is a float by Sterbenz, and K is a power of two.
- x̂₂ = fl(y₂) with y₂ = tK - (K - σ)T = Tσ - (T - t)K. Write x̂₂ = y₂ + η.

*Size of η.* By (*), (T - t)K > 26m²K = 26X, while 0 < Tσ < 13.7mσ = 13.7R and R = h²X <= 2^-14 X. So y₂ < 0 and |y₂| < (T - t)K < 41.2X. Rounding to nearest gives |η| <= e|y₂| < 41.2 eX = 41.2 mR, because eX = e m²K = m·(e h^-1 m) = m·(mσ) = mR.

*Forward error.* x̂₃ is the same number as in Theorem D, and only it was used. So (i) and (ii) hold.

*Residual.* Now x̂₂ + x̂₃ = Tσ + η, so

    r₂ = 3δ(1 - x̂₁) - (x̂₂ + x̂₃) = (15/8)σ(mT - ρ') - Tσ - η.

As before the first term is below 1.62R; more exactly, with T < 13.7m and e <= m²/256 it is below 25.7 mR. Also Tσ > 9R and |η| < 41.2 mR. With m <= 1/16,

    r₂ < (25.7m + 41.2m - 9)R <= (66.9/16 - 9)R < -4.8R.

*Size of x̂.* |x̂₁| <= 1. Since |y₂| < (T - t)K and (T - t)K is a float, |x̂₂| <= (T - t)K < 41.2X. So ||x̂|| <= 1 + √2·41.2X < 60, as before, and ω_s > 4.8R/(5.3·60 + 3.2) = 4.8R/321.2 > R/67. QED

*Other fused operations.* The corollary also holds if the other multiply-adds of MSM are fused: by section 3 this changes at most g in Step 4, within the same bound. It does not extend to Theorems B and C, which are not treated for fused Steps 7 and 8.

*Check on assumption (3): Step 4.* The last component of d̂ is exact and equals -t, which is also the last component of Aŵ; the first is h in both. So the only nonzero residual component in Step 5 is the second, as stated.

**What Theorem D settles.** Theorem C left forward stability with column-oriented solves open, and refuted backward stability only with e κ(B) -> infinity. Theorem D refutes both, for every order, with e κ(B) -> 0. It therefore also covers the cases of Theorem B (with a different example) and gives a real solver that satisfies (3) and still fails, which Theorem A does not.

**Why it fails.** With Aŵ = d̂ - r_w, Aẑ = u - r_z and all other steps exact, the MSM residual is r_w - θ̂₁ r_z (substitute). Here the tiny pivot h gives v^T ẑ an error of order m = e h^-2, so θ̂₁ has order m, and r_w and θ̂₁ r_z both have order R = e² h^-3. B^-1 can amplify this by h^-2, while forward stability allows e h^-2. The ratio is e h^-3, unbounded once h is much smaller than e^(1/3). This paragraph is an explanation, not part of the proof.
