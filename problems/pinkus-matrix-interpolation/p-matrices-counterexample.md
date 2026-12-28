# Counterexample to Pinkus's P-matrix interpolation conjecture

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Lean-verified ([details](lean/README.md)), except the summary of the cases where the conjecture is true. Not peer reviewed. Novelty and priority are not established.

Pinkus's P-matrix interpolation conjecture (A. Pinkus, *Electronic Journal of Linear Algebra* 11 (2004), §5, pp. 290–291) is **false** for $n=4, k=3$, and hence by elementary padding for every $n \ge 4$ and $3 \le k \le n-1$.

## Statement and counterexample

Take the integer matrices $X, Y \in \mathbb Z^{4 \times 3}$ given by
$$X = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \\ -1 & -1 & -1 \end{pmatrix}, \qquad
Y = \begin{pmatrix} -2 & 18 & -3 \\ -11 & -2 & -3 \\ 17 & 5 & 1 \\ -1 & -12 & 1 \end{pmatrix}.$$
Equivalently, $Y = A_0 X$ where
$$A_0 = \begin{pmatrix} 0 & 20 & -1 & 2 \\ -9 & 0 & -1 & 2 \\ 16 & 4 & 0 & -1 \\ -1 & -12 & 1 & 0 \end{pmatrix}.$$

1. **Full column rank.** The top $3\times 3$ block of $X$ is $I_3$, so $\det X[1\!:\!3,:] = 1 \neq 0$ and $\operatorname{rank}(X) = 3$. The top $3\times 3$ block of $Y$ has $\det Y[1\!:\!3,:] = -683 \neq 0$, so $\operatorname{rank}(Y) = 3$. (Also automatic from step 2.)

2. **Exact premise verification.** We must show that for every $c \in \mathbb R^3 \setminus \{0\}$,
   $$\max_{1 \le i \le 4} (Xc)_i (Yc)_i > 0.$$
   **Lemma (sufficiency of cross-product rays).** Write $u_1, \dots, u_4 \in \mathbb R^3$ for the rows of $X$ and $v_1, \dots, v_4 \in \mathbb R^3$ for the rows of $Y$. Suppose for contradiction that some $c \in \mathbb R^3 \setminus \{0\}$ satisfies $(u_i \cdot c)(v_i \cdot c) \le 0$ for all $i \in \{1,2,3,4\}$. Let $\sigma_i = \operatorname{sgn}(u_i \cdot c)$ and $\tau_i = \operatorname{sgn}(v_i \cdot c)$ in $\{-1,0,+1\}$, and define the closed polyhedral cone
   $$K = \{d \in \mathbb R^3 : \sigma_i (u_i \cdot d) \ge 0 \text{ if } \sigma_i \neq 0,\ u_i \cdot d = 0 \text{ if } \sigma_i = 0,\ \tau_i (v_i \cdot d) \ge 0 \text{ if } \tau_i \neq 0,\ v_i \cdot d = 0 \text{ if } \tau_i = 0\}.$$
   Then $K$ is nonempty ($c \in K \setminus \{0\}$) and pointed: if $d \in K \cap (-K)$, then $u_i \cdot d = 0$ for all $i$, which forces $d = 0$ since $u_1, u_2, u_3$ are the standard basis of $\mathbb R^3$. Every nonempty pointed closed polyhedral cone in $\mathbb R^3$ containing a nonzero vector has an extreme ray $\mathbb R_{\ge 0} r$ ($r \neq 0$). Any extreme ray in $\mathbb R^3$ must satisfy two linearly independent defining constraints with equality, so $r$ is a nonzero scalar multiple of $w \times w'$ for two linearly independent rows $w, w' \in \{u_1,\dots,u_4,v_1,\dots,v_4\}$. Since $r \in K$, every coordinate satisfies $(u_i \cdot r)(v_i \cdot r) \le 0$ (if either factor had zero sign at $c$, it vanishes at $r$; otherwise $\sigma_i \tau_i = -1$ and the product is nonpositive at $r$). Because $(u_i \cdot (-d))(v_i \cdot (-d)) = (u_i \cdot d)(v_i \cdot d)$, checking one nonzero representative of each cross-product line suffices.

   **Computed (exact).** [check_p_counterexample.py](checks/check_p_counterexample.py) checks all $\binom{8}{2} = 28$ pairs of row forms (indexed $0..3$ for $X$ and $4..7$ for $Y$) using exact `fractions.Fraction` arithmetic. All 28 cross products are nonzero, and every one yields at least one strictly positive product $(Xc)_i (Yc)_i$:

   | Pair | Reduced $d$ | $((Xd)_1(Yd)_1,\dots,(Xd)_4(Yd)_4)$ |
   |---|---|---|
   | $(0,1)$ | $(0, 0, 1)$ | $(0, 0, 1, -1)$ |
   | $(0,2)$ | $(0, -1, 0)$ | $(0, -2, 0, 12)$ |
   | $(0,3)$ | $(0, 1, -1)$ | $(0, 1, -4, 0)$ |
   | $(0,4)$ | $(0, 1, 6)$ | $(0, -20, 66, 42)$ |
   | $(0,5)$ | $(0, 3, -2)$ | $(0, 0, -26, 38)$ |
   | $(0,6)$ | $(0, -1, 5)$ | $(0, 13, 0, -68)$ |
   | $(0,7)$ | $(0, -1, -12)$ | $(0, -38, 204, 0)$ |
   | $(1,2)$ | $(1, 0, 0)$ | $(-2, 0, 0, 1)$ |
   | $(1,3)$ | $(-1, 0, 1)$ | $(1, 0, -16, 0)$ |
   | $(1,4)$ | $(-3, 0, 2)$ | $(0, 0, -98, 5)$ |
   | $(1,5)$ | $(-3, 0, 11)$ | $(81, 0, -440, -112)$ |
   | $(1,6)$ | $(1, 0, -17)$ | $(49, 0, 0, -288)$ |
   | $(1,7)$ | $(1, 0, 1)$ | $(-5, 0, 18, 0)$ |
   | $(2,3)$ | $(1, -1, 0)$ | $(-20, 9, 0, 0)$ |
   | $(2,4)$ | $(-9, -1, 0)$ | $(0, -101, 0, 210)$ |
   | $(2,5)$ | $(2, -11, 0)$ | $(-404, 0, 0, 1170)$ |
   | $(2,6)$ | $(-5, 17, 0)$ | $(-1580, 357, 0, 2388)$ |
   | $(2,7)$ | $(12, -1, 0)$ | $(-504, 130, 0, 0)$ |
   | $(3,4)$ | $(21, -1, -20)$ | $(0, 169, -6640, 0)$ |
   | $(3,5)$ | $(1, 8, -9)$ | $(169, 0, -432, 0)$ |
   | $(3,6)$ | $(1, -4, 3)$ | $(-83, 48, 0, 0)$ |
   | $(3,7)$ | $(-13, 2, 11)$ | $(-377, 212, -2200, 0)$ |
   | $(4,5)$ | $(-60, 27, 202)$ | $(0, 0, -137966, 10478)$ |
   | $(4,6)$ | $(33, -49, -316)$ | $(0, -33467, 0, 79348)$ |
   | $(4,7)$ | $(-18, 5, 42)$ | $(0, 310, -10038, 0)$ |
   | $(5,6)$ | $(13, -40, -21)$ | $(-8879, 0, 0, 21408)$ |
   | $(5,7)$ | $(-19, 7, 65)$ | $(589, 0, -14495, 0)$ |
   | $(6,7)$ | $(17, -18, -199)$ | $(4063, -8028, 0, 0)$ |

3. **Exact infeasibility certificate.** Since $\operatorname{rank}(X) = 3$ and $\mathbf 1^T X = 0$ where $\mathbf 1 = (1,1,1,1)^T$, the left nullspace of $X$ is spanned by $\mathbf 1$. Because $A_0 X = Y$, every real matrix $A \in \mathbb R^{4\times 4}$ satisfying $AX = Y$ has the form
   $$A(z) = A_0 + z \mathbf 1^T = \begin{pmatrix} z_1 & 20+z_1 & -1+z_1 & 2+z_1 \\ -9+z_2 & z_2 & -1+z_2 & 2+z_2 \\ 16+z_3 & 4+z_3 & z_3 & -1+z_3 \\ -1+z_4 & -12+z_4 & 1+z_4 & z_4 \end{pmatrix}$$
   for a unique $z = (z_1, z_2, z_3, z_4)^T \in \mathbb R^4$. Every principal minor $d_J(z) = \det A(z)[J, J]$ is strictly affine in $z$. By direct symbolic Leibniz expansion (verified in [check_p_counterexample.py](checks/check_p_counterexample.py)), the following five principal minors are:
   - $d_{\{1\}}(z) = z_1$,
   - $d_{\{4\}}(z) = z_4$,
   - $d_{\{2,3\}}(z) = 4 - 4z_2 + z_3$,
   - $d_{\{3,4\}}(z) = 1 - z_3 + z_4$,
   - $d_{\{1,2,3,4\}}(z) = -476 - 446z_1 + 239z_2 + 62z_3 - 683z_4$.

   Taking the positive integer linear combination with weights $(1784, 2245, 239, 487, 4)$ gives the exact identity for all $z \in \mathbb R^4$:
   $$1784\, d_{\{1\}}(z) + 2245\, d_{\{4\}}(z) + 239\, d_{\{2,3\}}(z) + 487\, d_{\{3,4\}}(z) + 4\, d_{\{1,2,3,4\}}(z) = -461.$$
   Indeed, checking term by term:
   - $z_1$: $1784 - 4 \cdot 446 = 0$,
   - $z_2$: $-239 \cdot 4 + 4 \cdot 239 = 0$,
   - $z_3$: $239 - 487 + 4 \cdot 62 = 0$,
   - $z_4$: $2245 + 487 - 4 \cdot 683 = 0$,
   - constant: $239 \cdot 4 + 487 \cdot 1 - 4 \cdot 476 = 956 + 487 - 1904 = -461$.

   If $A(z)$ were a P-matrix, all five principal minors would be strictly positive, forcing the left-hand side to be strictly positive, contradicting $-461 < 0$. Hence no real P-matrix satisfies $AX = Y$.

## Extension to all $n \ge 4$ and $3 \le k \le n-1$

Starting from any counterexample $(X, Y) \in \mathbb R^{n\times k} \times \mathbb R^{n\times k}$:
- **$(n, k) \mapsto (n+1, k+1)$:** replace $(X, Y)$ by $\bigl(\operatorname{diag}(X, 1),\ \operatorname{diag}(Y, 1)\bigr)$. Both padded matrices have full column rank. For any $(c, t) \neq 0$, if $t \neq 0$ the last coordinate product is $t^2 > 0$, while if $t = 0$ some earlier coordinate product is positive. Any P-matrix interpolant has a leading $n\times n$ principal submatrix interpolating $(X, Y)$, impossible.
- **$(n, k) \mapsto (n+1, k)$:** append a row of zeros to both $X$ and $Y$. Both remain rank $k$, the premise is unchanged (the appended row contributes $0$), and any P-matrix interpolant has a leading $n\times n$ principal submatrix interpolating $(X, Y)$, impossible.

Combined with the cited $k=1$ (Johnson–Smith 2001) and $k=n$ (Fiedler–Pták) results and the proved $k=2$ theorem ([p-matrices-two-vectors.md](p-matrices-two-vectors.md)), this classifies all pairs $(n, k)$ with $1 \le k \le n$: true for $k \in \{1, 2, n\}$ (in particular all $n \le 3$), and false for all $n \ge 4$ with $3 \le k \le n-1$.
