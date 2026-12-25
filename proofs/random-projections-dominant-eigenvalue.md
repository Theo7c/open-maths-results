# The dominant eigenvalue of a product of $d$ random projections in $\mathbb R^d$ is real with high probability

*Work in progress, 25 December 2026. AI-assisted. Not peer reviewed, not checked by a human mathematician, not formally verified in Lean. Novelty is not established. Author line: not yet decided. See [PROVENANCE](../PROVENANCE.md). Left to Solve catalogue ID: `mo-485413-large-power`.*

## Abstract

Let $v_1,\dots,v_d$ be independent uniform unit vectors in $\mathbb R^d$ and let $A=(I-v_dv_d^{\mathsf T})\cdots(I-v_1v_1^{\mathsf T})$. We prove that, with probability $1-O(d^{-1/4}(\log d)^{1/2})$, $A$ has a simple real eigenvalue in $(0,1)$ that is strictly larger in modulus than every other eigenvalue. Consequently $\lim_{d\to\infty}\limsup_{s\to\infty}\Pr(\operatorname{tr}(A^s)<\|A^s\|_F^2)=0$. The proof writes $A$ as a Gauss–Seidel iteration matrix, passes exactly to a Gaussian matrix, and shows that near the top of the spectrum the non-symmetric part is a small perturbation of a symmetric matrix with a spectral gap.

## 1. Result and context

### 1.1 Statement

Throughout, $\|\cdot\|$ is the operator norm on $\mathbb C^d$ and $\|\cdot\|_F$ the Frobenius norm. For $d\ge 2$ let $v_1,\dots,v_d$ be independent and uniformly distributed on the unit sphere of $\mathbb R^d$, and put
$$A=A(v_1,\dots,v_d)=(I-v_dv_d^{\mathsf T})\cdots(I-v_1v_1^{\mathsf T}).$$

Let $\mathrm{Good}_d$ be the event that $A$ has a real eigenvalue $\lambda_*\in(0,1)$ of algebraic multiplicity one such that $|\lambda|<\lambda_*$ for every other eigenvalue $\lambda$ of $A$.

This event is measurable. The real $d\times d$ matrices with the stated property form an open set: under a small real perturbation, exactly one eigenvalue stays near $\lambda_*$. It is real, because nonreal eigenvalues of a real matrix come in conjugate pairs, and it still lies in $(0,1)$ and dominates the others, by continuity of the roots of the characteristic polynomial. Since $A$ is a continuous function of $(v_1,\dots,v_d)$, $\mathrm{Good}_d$ is a Borel set.

> **Theorem 1.** $\Pr(\mathrm{Good}_d)\to1$ as $d\to\infty$. More precisely, $1-\Pr(\mathrm{Good}_d)=O\big(d^{-1/4}(\log d)^{1/2}\big)$.

In particular, the probability that an eigenvalue of largest modulus is nonreal tends to $0$. For $s\ge1$ let
$$p_{d,s}=\Pr\big(\operatorname{tr}(A^s)<\|A^s\|_F^2\big).$$

> **Corollary 2.** $\limsup_{s\to\infty}p_{d,s}\le1-\Pr(\mathrm{Good}_d)$ for every $d$. Hence $\lim_{d\to\infty}\limsup_{s\to\infty}p_{d,s}=0$.

*Proof of Corollary 2 from Theorem 1.* On $\mathrm{Good}_d$ write $A=\lambda_*P+R$, where $P$ is the rank-one spectral projection of $\lambda_*$, $PR=RP=0$, and the spectral radius of $R$ is less than $\lambda_*$. Then $\operatorname{tr}(A^s)/\lambda_*^s\to1$. By Gelfand's formula $(R/\lambda_*)^s\to0$, so $\|A^s\|_F/\lambda_*^s\to\|P\|_F$. As $\lambda_*<1$,
$$\frac{\|A^s\|_F^2}{\lambda_*^s}=\lambda_*^s\Big(\frac{\|A^s\|_F}{\lambda_*^s}\Big)^2\to0 .$$
So at every point of $\mathrm{Good}_d$ the indicator of $\{\operatorname{tr}(A^s)<\|A^s\|_F^2\}$ is $0$ for all large $s$. By dominated convergence $\Pr(\mathrm{Good}_d\cap\{\operatorname{tr}(A^s)<\|A^s\|_F^2\})\to0$ as $s\to\infty$, and the complement contributes at most $1-\Pr(\mathrm{Good}_d)$. $\square$

The exponent $1/4$ is what the method gives; we do not claim it is optimal. The constants are large, so the theorem carries no useful information for small $d$.

### 1.2 Background and related work

**Source of the question.** Bulatov [MO1] observed empirically that $\operatorname{tr}(A^{2s})\le\|A^s\|_F^2\le\operatorname{tr}(A^s)$, with the upper bound appearing to need large $d$ or $s$, and asked for an explanation. The lower bound is Cauchy–Schwarz, as N. Johnston notes in the comments there. (The order of the factors is not specified in [MO1]. Reversing it replaces $A$ by $A^{\mathsf T}$, which changes neither side.) When we looked, on 25 December 2026, the question had no posted answer. The iterated limit treated here was posed as a separate problem on Left to Solve [LTS], which also states that $\lim_sp_{d,s}$ exists for each fixed $d\ge3$ and equals half the probability that the dominant eigenvalue is nonreal. That formula is disputed and should not be taken as established: a reviewer on the pull request that proposed the problem [PR] objects that it omits negative real dominant eigenvalues, and gives an example with $d=4$. We have not verified the objection, and we do not use the formula.

**Reported results in other regimes.** Issue 182404 of the Left to Solve repository [I], by the GitHub user balacccpbule-ux, reports the following.

* For every fixed $d\ge3$ there is $\eta_d>0$ with $p_{d,s}\ge\eta_d$ for all large $s$. So the limit $d\to\infty$ in Corollary 2 cannot be dispensed with.
* For $d=3$, $\lim_sp_{d,s}$ exists and equals $\frac12\Pr(A\text{ has a nonreal eigenvalue})$.
* A follow-up comment in the same issue reports that $p_{d,1}\to\frac12$, that $p_{d,s}\to0$ exponentially in $d$ for each fixed $s\ge2$ (with constants depending on $s$), and that the upper inequality holds simultaneously for all integers $2\le s\le\lfloor(\log d)/3\rfloor$ with probability tending to one. Its author describes these as written derivations, not end-to-end Lean proofs.

In those large-$d$ results $s$ is fixed or grows slowly with $d$. Here $s\to\infty$ first, for fixed $d$, and the question becomes one about the dominant eigenvalue. Neither regime obviously implies the other. We read the issue, its comments, the linked English READMEs and the source of the linked Chinese manuscript. They contain no result for the limit $d\to\infty$ taken after $s\to\infty$, which is the limit in Corollary 2; the README on high dimension says that powers growing arbitrarily fast relative to $d$ remain outside its bound. We did not review the linked code or Lean files, and we have not checked any of those results.

**The same product for large $d$.** Answers to an earlier question of Bulatov [MO2] give limiting moments of the spectrum of the same product, such as $\frac1d\mathbb E\operatorname{tr}A^m\to e^{-m}m^m/m!$ (T. D. Ahle), and singular-value moments (C. Beenakker). Beenakker [B] treats singular-value moments of products of truncated Haar matrices whose size and length grow together. These concern averages over the spectrum or singular values, not the single largest eigenvalue. An answer by Xiangxiang Xu to [MO3] writes the trace of such a product through the strictly triangular part of the Gram matrix, the same ingredient as in the representation of Section 2.

**Reported simulations.** A reviewer on [PR] reports Monte Carlo estimates in which the dominant eigenvalue is nonreal with probability about $0.2/d$ for $6\le d\le48$. This is numerical evidence only, and we have not checked it. It suggests that the rate in Theorem 1 is far from sharp.

We make no claim of priority for Theorem 1.

### 1.3 Idea of the proof

Writing an eigenvalue of $A$ as $\lambda=1-1/\mu$, the numbers $\mu$ are the eigenvalues of $\frac12+W^{-1/2}(\frac12D+K)W^{-1/2}$, where $W=X^{\mathsf T}X/d$ for a $d\times d$ Gaussian matrix $X$, $D=\operatorname{diag}(W)\approx I$, and $K$ is antisymmetric. The smallest eigenvalues of $W$ are of order $d^{-2}$, with ratios of order one, so the symmetric part has a large, well-separated top eigenvalue. In the eigenbasis of $W$ the entries of $K$ are of order $d^{-1/2}$, because the eigenvectors are Haar distributed. The antisymmetric part is therefore a small perturbation, the top eigenvalue stays real, and it remains to compare moduli.

## 2. Exact reduction to a Gaussian matrix

Let $X$ be a $d\times d$ matrix of independent $N(0,1)$ entries with columns $x_1,\dots,x_d$. By rotational invariance we may take $v_i=x_i/|x_i|$. Almost surely $X$ is invertible and all $x_i\neq0$; we work on this event. Put
$$W=\tfrac1dX^{\mathsf T}X,\qquad D=\operatorname{diag}(W),\qquad L=\text{strictly lower triangular part of }W,\qquad K=\tfrac12(L-L^{\mathsf T}).$$
$K$ is real antisymmetric and $D+L=\frac12W+\frac12D+K$. Let $0<\ell_1<\dots<\ell_d$ be the eigenvalues of $W$, almost surely distinct (Section 4).

Let $V=[v_1,\dots,v_d]$ and let $L_V$ be the strictly lower triangular part of $V^{\mathsf T}V$. The map $x\mapsto Ax$ subtracts $\sum_ic_iv_i$, where $c_i=v_i^{\mathsf T}(x-\sum_{j<i}c_jv_j)$, i.e. $(I+L_V)c=V^{\mathsf T}x$. Hence
$$A=I-V(I+L_V)^{-1}V^{\mathsf T},$$
which is similar, through $V$, to $I-(I+L_V)^{-1}V^{\mathsf T}V$. With $S=\operatorname{diag}(1/|x_i|)$ we have $V^{\mathsf T}V=d\,SWS$ and $I+L_V=d\,S(D+L)S$, so
$$(V^{\mathsf T}V)^{-1}(I+L_V)=S^{-1}\,W^{-1}(D+L)\,S .$$
Thus $A$ is similar to $I-C^{-1}$ with $C=W^{-1}(D+L)=\frac12+W^{-1}(\frac12D+K)$. The normalisation of the columns has cancelled exactly.

Consequently the eigenvalues of $A$, with algebraic multiplicity, are $\lambda=1-1/\mu$ with $\mu=\frac12+\nu$, where $\nu$ runs over the eigenvalues of $W^{-1/2}(\frac12D+K)W^{-1/2}$. If $x$ is a unit eigenvector for $\nu$ and $y=W^{-1/2}x$, then $\operatorname{Re}\nu=\frac12y^*Dy>0$, because $y^*Ky$ is purely imaginary. A direct computation gives
$$\lambda=\frac{\nu-\frac12}{\nu+\frac12},\qquad|\lambda|^2=1-\frac{2\varphi}{1+\varphi},\qquad\varphi=\frac{\operatorname{Re}\nu}{|\nu|^2+\frac14}>0. \tag{1}$$
So $|\lambda|$ is a strictly decreasing function of $\varphi$, and $\lambda$ is real if and only if $\nu$ is.

Rescale by $z=2\ell_1\nu$. The numbers $z$ are the eigenvalues of
$$B=H+J,\qquad H=\ell_1W^{-1/2}DW^{-1/2},\qquad J=2\ell_1W^{-1/2}KW^{-1/2}.$$
Here $H$ is symmetric positive definite, $J$ is real antisymmetric, and
$$\varphi=\frac{2\ell_1\operatorname{Re}z}{|z|^2+\ell_1^2}. \tag{2}$$

## 3. A deterministic criterion

Put
$$\rho=\max_i|D_{ii}-1|,\qquad\eta=\|J\|,\qquad\kappa=\frac{2\|K\|}{\min_iD_{ii}} .$$

> **Proposition 3.** Suppose that for some $\delta\in(0,1)$
> $$\frac{\ell_1}{\ell_2}\le1-\delta,\qquad\rho+\eta<\frac\delta4,\qquad\kappa\eta+\frac{\ell_1\|W\|}{\min_iD_{ii}}\le\frac\delta2. \tag{3}$$
> Then $A$ has the property defining $\mathrm{Good}_d$.

The second condition gives $\rho<\frac14$, so $\min_iD_{ii}>\frac34>0$ and the quotients are meaningful.

*Proof.* *The top eigenvalue.* The symmetric matrix $H_0=\ell_1W^{-1}$ has the simple eigenvalue $1$, and its other eigenvalues $\ell_1/\ell_i$ are at most $1-\delta$. Also
$$\|H-H_0\|=\|\ell_1W^{-1/2}(D-I)W^{-1/2}\|\le\ell_1\|W^{-1}\|\rho=\rho .$$
For $t\in[0,1]$ let $M_t=H_0+t(H-H_0+J)$, so $M_1=B$. As $H_0$ is symmetric, every eigenvalue of $M_t$ is within $r:=\rho+\eta<\delta/4$ of $\operatorname{spec}(H_0)$. So each eigenvalue of $M_t$ either satisfies $|z-1|\le r$ or has $\operatorname{Re}z\le1-\delta+r<1-\frac{3\delta}4$. None lies on the circle $|z-1|=\delta/4$, and by continuity in $t$ the number inside, counted with multiplicity, is constant and equal to $1$. Hence $B$ has exactly one eigenvalue $z_1$ with $|z_1-1|<\delta/4$, and it is simple. Since $B$ is real, $\bar z_1$ is also such an eigenvalue, so $z_1$ is real, and $z_1>1-\frac\delta4$.

*The other eigenvalues.* Let $z=a+ib$ be any other eigenvalue, so $a<1-\frac{3\delta}4$. Let $x$ be a unit eigenvector and $y=W^{-1/2}x$. Since $x^*Hx$ is real and $x^*Jx$ is imaginary,
$$a=x^*Hx=\ell_1y^*Dy\ge\ell_1\big(\min_iD_{ii}\big)|y|^2>0,\qquad|b|=|x^*Jx|=2\ell_1|y^*Ky|\le2\ell_1\|K\||y|^2\le\kappa a,$$
and also $|b|\le\eta$. Therefore $b^2/a\le\kappa\eta$. Moreover $1=y^*Wy\le\|W\||y|^2$, so $a\ge\ell_1\min_iD_{ii}/\|W\|$ and $\ell_1^2/a\le\ell_1\|W\|/\min_iD_{ii}$. By (2) and (3),
$$\frac{2\ell_1}{\varphi(z)}=a+\frac{b^2}a+\frac{\ell_1^2}a<1-\frac{3\delta}4+\frac\delta2=1-\frac\delta4<z_1<z_1+\frac{\ell_1^2}{z_1}=\frac{2\ell_1}{\varphi(z_1)} .$$
So $\varphi(z)>\varphi(z_1)$, and by (1) the eigenvalue of $A$ corresponding to $z$ is strictly smaller in modulus than $\lambda_*:=\lambda(z_1)$, which is real and simple.

*Position of $\lambda_*$.* Since $\min_iD_{ii}\le\|W\|$, we get $\ell_1\le\ell_1\|W\|/\min_iD_{ii}\le\frac\delta2<1-\frac\delta4<z_1$. So $\nu_1=z_1/(2\ell_1)>\frac12$, and (1) gives $0<\lambda_*<1$. $\square$

## 4. The small eigenvalues of $W$

The ordered eigenvalues of $W$ have joint density
$$c_d\prod_i\ell_i^{-1/2}e^{-d\ell_i/2}\prod_{i<j}(\ell_j-\ell_i),\qquad0<\ell_1<\dots<\ell_d. \tag{4}$$
This is the real Wishart (Laguerre, $\beta=1$) density: [ER, eq. (4.5)] with $\beta=1$ and $m=n=d$, where the exponent is $a-p=\frac d2-\frac{d+1}2=-\frac12$, after dividing the matrix by $d$. See also [DE, eq. (3)] and [E, eq. (3.10)].

> **Lemma 4.** For every $d\ge2$:
>
> (a) $\Pr(\ell_1/\ell_2>1-\delta)\le\delta$ for $0<\delta<1$;
>
> (b) $\Pr(d^2\ell_1>u)\le e^{-u/2}$ for $u\ge0$;
>
> (c) $\Sigma:=\sum_{i=1}^d\ell_1/\ell_i$ satisfies $\mathbb E\,\Sigma\le6$.

*Proof of (a).* Given $\ell_2,\dots,\ell_d$, the density of $\ell_1$ on $(0,\ell_2)$ is proportional to $\ell^{-1/2}e^{-d\ell/2}\prod_{j\ge2}(\ell_j-\ell)$. This is a product of positive decreasing functions, hence decreasing. A decreasing density on $(0,\ell_2)$ gives the final interval $((1-\delta)\ell_2,\ell_2)$ mass at most $\delta$.

*Proof of (b).* In the integral of (4) over $\{\ell_1>u/d^2\}$ substitute $\ell_i=u/d^2+m_i$. The differences are unchanged, $(m_i+u/d^2)^{-1/2}\le m_i^{-1/2}$, and the exponentials contribute the factor $\exp(-\frac d2\cdot d\cdot\frac u{d^2})=e^{-u/2}$. What remains is at most the total integral.

*Proof of (c).* Let $t=d^{-2}$, $T=\sum_i(\ell_i+t)^{-1}$, $T_2=\sum_i(\ell_i+t)^{-2}$. We first show
$$\mathbb E\big[tT^2+tT_2+d\,tT\big]=d^2+\mathbb E\,T. \tag{5}$$

Let $f(\ell)=\ell/(\ell+t)$, so $0<f<1$ and $f'(\ell)=t/(\ell+t)^2$. Let
$$\tilde p(\ell)=\frac{c_d}{d!}\prod_k\ell_k^{-1/2}e^{-d\ell_k/2}\prod_{a<b}|\ell_a-\ell_b|\qquad\text{on }(0,\infty)^d$$
be the symmetrised density. Off the collision set $\{\ell_i=\ell_j\text{ for some }j\neq i\}$,
$$\partial_{\ell_i}\big(f(\ell_i)\tilde p\big)=\Big[f'(\ell_i)-\frac{f(\ell_i)}{2\ell_i}-\frac d2f(\ell_i)+\sum_{j\ne i}\frac{f(\ell_i)}{\ell_i-\ell_j}\Big]\tilde p . \tag{6}$$

*Integrability.* Each term of (6) is in $L^1((0,\infty)^d)$. The first three terms inside the brackets are bounded: $0<f'\le1/t$, $f(\ell_i)/(2\ell_i)=1/(2(\ell_i+t))\le1/(2t)$, and $f<1$. In the interaction terms the singular factor $1/(\ell_i-\ell_j)$ cancels against the factor $|\ell_i-\ell_j|$ of $\tilde p$. What is left is bounded in absolute value by a constant times $\prod_{\{a,b\}\neq\{i,j\}}|\ell_a-\ell_b|\prod_k\ell_k^{-1/2}e^{-d\ell_k/2}$, which is integrable.

*Boundary terms.* Fix $i$ and distinct positive values of the other coordinates. As a function of $\ell_i$, $f(\ell_i)\tilde p$ is smooth between consecutive collision points and vanishes at each collision point, because of the factor $|\ell_i-\ell_j|$. It is $O(\ell_i^{1/2})$ as $\ell_i\to0$ and decays exponentially as $\ell_i\to\infty$. The fundamental theorem of calculus on each interval shows that the integral of (6) over $\ell_i\in(0,\infty)$ is $0$ for almost every choice of the other coordinates. By Fubini, justified by the integrability above, the integral of (6) over $(0,\infty)^d$ is $0$.

*Summation over $i$.* We have $\sum_if'(\ell_i)=tT_2$, $\sum_if(\ell_i)/(2\ell_i)=\frac12T$ and $\sum_if(\ell_i)=d-tT$. Pairing $(i,j)$ with $(j,i)$ and using $\frac{f(x)-f(y)}{x-y}=\frac t{(x+t)(y+t)}$,
$$\sum_{i\neq j}\frac{f(\ell_i)}{\ell_i-\ell_j}=\sum_{i<j}\frac t{(\ell_i+t)(\ell_j+t)}=\frac t2(T^2-T_2).$$
So $\mathbb E[tT_2-\frac12T-\frac d2(d-tT)+\frac t2(T^2-T_2)]=0$, which is (5).

*Conclusion.* $T\le d/t$ is bounded, so $\mathbb E\,T^2<\infty$. By (5), after dropping nonnegative terms and multiplying by $d^2=1/t$, $\mathbb E\,T^2\le d^4+d^2(\mathbb E\,T^2)^{1/2}$. With $w=(\mathbb E\,T^2)^{1/2}/d^2$ this reads $w^2\le1+w$, so $w\le\frac{1+\sqrt5}2<1.62$. Since $\ell_1\le\ell_i$, $\ell_1/\ell_i\le(\ell_1+t)/(\ell_i+t)$, and therefore
$$\Sigma\le(\ell_1+t)T=(1+d^2\ell_1)\frac T{d^2}.$$
By (b), $\mathbb E(d^2\ell_1)\le2$ and $\mathbb E(d^2\ell_1)^2\le8$, so $\mathbb E(1+d^2\ell_1)^2\le13$. Cauchy–Schwarz gives $\mathbb E\,\Sigma\le1.62\sqrt{13}<6$. $\square$

## 5. The antisymmetric part in the eigenbasis of $W$

For fixed $U\in O(d)$, $XU^{\mathsf T}$ has the law of $X$, so $UWU^{\mathsf T}$ has the law of $W$. Taking $U$ Haar distributed and independent of $X$, and using that $UQ_0$ is again Haar distributed and independent of $W$ when $Q_0=Q_0(W)$ is a Borel function of $W$ (on the almost sure event of simple spectrum, take unit eigenvectors whose first nonzero entry is positive), we may replace $W$ by $UWU^{\mathsf T}$, which has the same law, and so assume that
$$W=Q\Lambda Q^{\mathsf T},\qquad\Lambda=\operatorname{diag}(\ell_1,\dots,\ell_d),\qquad Q\in O(d)\text{ Haar distributed and independent of }\Lambda .$$
Let $q_1,\dots,q_d$ be the columns of $Q$ and $K'=Q^{\mathsf T}KQ$. Note that $\|W\|=\ell_d$ is a function of $\Lambda$, and $K'_{ii}=0$.

> **Lemma 5.** Let $d\ge5$ and $i\neq j$. Then $\mathbb E[(K'_{ij})^2\mid\Lambda]\le\dfrac{2\|W\|^2}{d-3}$.

*Proof.* Since $K_{ab}=\frac12\operatorname{sgn}(a-b)W_{ab}$ with $\operatorname{sgn}(0)=0$, we have $K'_{ij}=\langle W,N\rangle$, where $\langle Y,Z\rangle=\operatorname{tr}(Y^{\mathsf T}Z)$ and
$$N_{ab}=\tfrac12\operatorname{sgn}(a-b)\,q_i(a)\,q_j(b),\qquad\|N\|_F\le\tfrac12,\qquad\operatorname{tr}N=0 .$$

*Conditional structure.* Let $n=d-2\ge3$ and $U=\operatorname{span}(q_i,q_j)^\perp$. Choose an orthonormal basis of $U$, as the columns of a $d\times n$ matrix $G=G(q_i,q_j)$, in a Borel measurable way: for example, apply Gram–Schmidt to $q_i,q_j,e_1,\dots,e_d$ in this order, discarding vectors that are linearly dependent on the earlier ones. By invariance of Haar measure, given $(\Lambda,q_i,q_j)$ the remaining columns of $Q$ are the columns of $GO$, with $O$ Haar distributed on $O(n)$. Let $\Lambda'$ be the diagonal matrix of the eigenvalues $\ell_k$, $k\notin\{i,j\}$, and
$$m=\tfrac1n\operatorname{tr}\Lambda'\in[0,\|W\|],\qquad\Lambda'_0=\Lambda'-mI_n .$$
Then $W=\ell_iq_iq_i^{\mathsf T}+\ell_jq_jq_j^{\mathsf T}+mGG^{\mathsf T}+G\,O\Lambda'_0O^{\mathsf T}G^{\mathsf T}$. Put $\alpha=q_i^{\mathsf T}Nq_i$ and $\beta=q_j^{\mathsf T}Nq_j$. Since $\langle GG^{\mathsf T},N\rangle=\operatorname{tr}N-\alpha-\beta=-(\alpha+\beta)$,
$$K'_{ij}=(\ell_i-m)\alpha+(\ell_j-m)\beta+F,\qquad F=\langle O\Lambda'_0O^{\mathsf T},N_0\rangle, \tag{7}$$
where $N_0$ is the traceless symmetric part of $G^{\mathsf T}NG$. In particular $\|N_0\|_F\le\|N\|_F\le\frac12$.

*The terms $\alpha,\beta$.* We have $\alpha=\frac12\sum_bh(b)q_i(b)q_j(b)$ with $h(b)=\sum_a\operatorname{sgn}(a-b)q_i(a)^2$, so $|h|\le1$. Given $q_i$, the vector $q_j$ is uniform on the unit sphere of $q_i^\perp$, whose second-moment matrix is $\frac1{d-1}$ times the projection on $q_i^\perp$. Hence $\mathbb E\,\alpha^2\le\frac1{4(d-1)}$. Exchanging the roles of $q_i$ and $q_j$, $\mathbb E\,\beta^2\le\frac1{4(d-1)}$. Both bounds hold conditionally on $\Lambda$.

*The term $F$.* Let $\mathcal S_0$ be the real vector space of traceless symmetric $n\times n$ matrices, of dimension $\frac{n(n+1)}2-1=\frac{(n-1)(n+2)}2$, with inner product $\langle\cdot,\cdot\rangle$, and let $O(n)$ act by conjugation. Write $\Xi=O\Lambda_0'O^{\mathsf T}\in\mathcal S_0$ and define
$$\mathcal T:\mathcal S_0\to\mathcal S_0,\qquad\mathcal T(Y)=\mathbb E\big[\langle\Xi,Y\rangle\,\Xi\mid\Lambda\big].$$

* $\mathcal T$ is self-adjoint, because $\langle\mathcal T(Y),Z\rangle=\mathbb E[\langle\Xi,Y\rangle\langle\Xi,Z\rangle\mid\Lambda]$ is symmetric in $(Y,Z)$. So $\mathcal T$ has a real eigenvalue $\tau$.
* $\mathcal T$ commutes with the action of $O(n)$, by invariance of Haar measure. So $\ker(\mathcal T-\tau)$ is a nonzero invariant subspace.
* $\mathcal S_0$ has no invariant subspace other than $0$ and itself. Let $\mathcal V\neq0$ be invariant. Diagonalising a nonzero element shows that $\mathcal V$ contains some $\operatorname{diag}(y)\ne0$ with $\sum_ky_k=0$, so $y_a\neq y_b$ for some $a,b$. Subtracting its conjugate by the transposition $(a\,b)$ gives $E_{aa}-E_{bb}\in\mathcal V$ (matrix units). Conjugating by permutations gives all $E_{kk}-E_{ll}$, and by rotations through $45^\circ$ in coordinate planes all $E_{kl}+E_{lk}$, $k\neq l$. These span $\mathcal S_0$.

Hence $\mathcal T=\tau\,\mathrm{Id}$. The self-adjointness matters: over $\mathbb R$, Schur's lemma alone would only say that the operators commuting with the action form a division algebra. Taking traces, $\tau\frac{(n-1)(n+2)}2=\mathbb E[\|\Xi\|_F^2\mid\Lambda]=\|\Lambda_0'\|_F^2\le n\|W\|^2$. Therefore
$$\mathbb E[F^2\mid\Lambda,q_i,q_j]=\tau\|N_0\|_F^2\le\frac{2n\|W\|^2}{(n-1)(n+2)}\cdot\frac14\le\frac{\|W\|^2}{2(n-1)}=\frac{\|W\|^2}{2(d-3)} .$$
Also $\mathbb E[F\mid\Lambda,q_i,q_j]=0$, since $\mathbb E[O\Lambda'_0O^{\mathsf T}\mid\Lambda]$ is a multiple of the identity with trace zero.

*Combination.* In (7), $|\ell_i-m|$ and $|\ell_j-m|$ are at most $\|W\|$, and $F$ is conditionally orthogonal to the other two terms. Using $(x+y)^2\le2x^2+2y^2$,
$$\mathbb E[(K'_{ij})^2\mid\Lambda]\le\|W\|^2\Big(\frac1{d-1}+\frac1{2(d-3)}\Big)\le\frac{2\|W\|^2}{d-3}.\qquad\square$$

**Consequence for $\eta$.** The entries of $Q^{\mathsf T}JQ$ are $2\ell_1K'_{ij}/(\ell_i\ell_j)^{1/2}$. By Lemma 5,
$$\mathbb E[\eta^2\mid\Lambda]\le\mathbb E[\|J\|_F^2\mid\Lambda]\le\frac{8\|W\|^2}{d-3}\sum_{i\neq j}\frac{\ell_1^2}{\ell_i\ell_j}\le\frac{8\|W\|^2}{d-3}\,\Sigma^2 ,$$
and by Jensen's inequality, conditionally on $\Lambda$,
$$\mathbb E[\eta\mid\Lambda]\le\big(\mathbb E[\eta^2\mid\Lambda]\big)^{1/2}\le\|W\|\Big(\frac8{d-3}\Big)^{1/2}\Sigma . \tag{8}$$
Because the square root is taken before averaging over $\Lambda$, only the first moment $\mathbb E\,\Sigma\le6$ will be needed, not $\mathbb E\,\Sigma^2$.

> **Lemma 6.** $\|K\|\le g\|W\|$ with $g=\lceil\log_2d\rceil$.

*Proof.* $\|K\|\le\|L\|$. Sort the pairs $a>b$ in $\{1,\dots,d\}$ by the most significant binary digit in which $a-1$ and $b-1$ differ. This writes $L$ as a sum of $g$ matrices. In each of them, the blocks indexed by the common higher digits occupy disjoint sets of rows and disjoint sets of columns, and each block is a submatrix of $W$. So each of the $g$ matrices has norm at most $\|W\|$. $\square$

## 6. Proof of Theorem 1

Let $d\ge5$, $g=\lceil\log_2d\rceil$ and $\delta\in(0,1)$. Consider five exceptional events.

1. $\{\ell_1/\ell_2>1-\delta\}$. By Lemma 4(a) its probability is at most $\delta$.

2. $\{\|W\|>9\}=\{\|X\|>3\sqrt d\}$. Its probability is at most $e^{-d/2}$, by the bound $\Pr(\|X\|\ge2\sqrt d+r)\le e^{-r^2/2}$ [DS, Theorem II.13] with $r=\sqrt d$. The bound also follows from $\mathbb E\|X\|\le2\sqrt d$ [V, Theorem 5.32] and Gaussian concentration for the $1$-Lipschitz function $X\mapsto\|X\|$ [V, Proposition 5.34].

3. $\{\rho>\delta/8\}$. Here $dD_{ii}=|x_i|^2$ has the $\chi^2_d$ law. For $0<u<1$, optimising the exponential Markov bound with $\mathbb E\,e^{\theta\chi^2_d}=(1-2\theta)^{-d/2}$ gives
$$\Pr(\chi_d^2/d\ge1+u)\le e^{-\frac d2(u-\log(1+u))},\qquad\Pr(\chi_d^2/d\le1-u)\le e^{-\frac d2(-\log(1-u)-u)} .$$
Since $u-\log(1+u)\ge u^2/4$ on $[0,1]$ (compare derivatives: $\frac u{1+u}\ge\frac u2$) and $-\log(1-u)-u\ge u^2/2$, both are at most $e^{-du^2/8}$. A union bound with $u=\delta/8$ bounds the probability of this event by $2d\,e^{-d\delta^2/512}$. Off this event $\min_iD_{ii}\ge\frac12$.

4. $\{\ell_1>\delta/72\}$. By Lemma 4(b) its probability is at most $e^{-d^2\delta/144}$.

5. $\{\|W\|\le9,\ \eta>\delta/(144g)\}$. The event $\{\|W\|\le9\}$ is determined by $\Lambda$, so by Markov's inequality, (8) and Lemma 4(c) the probability is at most
$$\frac{144g}\delta\,\mathbb E\big[\mathbf 1_{\{\|W\|\le9\}}\,\mathbb E[\eta\mid\Lambda]\big]\le\frac{144g}\delta\cdot9\Big(\frac8{d-3}\Big)^{1/2}\cdot6\le\frac{22000\,g}{\delta\sqrt{d-3}} .$$

Off all five events, (3) holds. The first condition is immediate. For the second, $\rho+\eta\le\frac\delta8+\frac\delta{144}<\frac\delta4$. For the third, Lemma 6 gives $\kappa\le2\cdot9g/\frac12=36g$, so $\kappa\eta\le\frac\delta4$, while $\ell_1\|W\|/\min_iD_{ii}\le\frac\delta{72}\cdot9\cdot2=\frac\delta4$. By Proposition 3, for all $d\ge5$ and $\delta\in(0,1)$,
$$1-\Pr(\mathrm{Good}_d)\le\delta+\frac{22000\,g}{\delta\sqrt{d-3}}+e^{-d/2}+2d\,e^{-d\delta^2/512}+e^{-d^2\delta/144}. \tag{9}$$

*Convergence.* For fixed $\delta$, let $d\to\infty$ in (9): $\limsup_d(1-\Pr(\mathrm{Good}_d))\le\delta$. As $\delta\in(0,1)$ is arbitrary, $\Pr(\mathrm{Good}_d)\to1$.

*Rate.* Take $\delta=d^{-1/4}g^{1/2}$. This is less than $1$ exactly when $g^2<d$, which holds for all $d\ge37$. The first two terms of (9) are then $O(d^{-1/4}g^{1/2})$. The other three are $e^{-d/2}$, $2d\exp(-\sqrt d\,g/512)$ and $\exp(-d^{7/4}g^{1/2}/144)$. The second of these is only stretched-exponentially small, not exponentially small in $d$, but all three are $O(d^{-1/4})$. Hence $1-\Pr(\mathrm{Good}_d)=O(d^{-1/4}(\log d)^{1/2})$. $\square$

## References

"Opened" means that we read the cited statement in the version named. "Not opened" means that we did not.

**[B]** C. Beenakker, arXiv:2501.11085, on singular-value moments of products of truncated Haar matrices. **Opened** (arXiv version); not checked by us.

**[DE]** I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002), 5830–5847; arXiv:math-ph/0206043. **Opened** (arXiv version), eq. (3). **Not opened**: the journal version.

**[DS]** K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*, in: Handbook of the Geometry of Banach Spaces, Vol. 1 (W. B. Johnson and J. Lindenstrauss, eds.), Elsevier, 2001, pp. 317–366; Addenda and Corrigenda in Vol. 2, 2003, pp. 1819–1820. **Opened** in the authors' preprint (math.uwaterloo.ca/~krdavids/Preprints/DavSzHB.pdf), where the result is Theorem II.13. Also **opened**: the authors' posted addenda (case.edu/artsci/math/szarek/TeX/AddendumDavSza.pdf), which call it Theorem 2.13 and correct a middle expression in it, not the final bound used here. **Not opened**: the printed volumes.

**[E]** A. Edelman, *Eigenvalues and condition numbers of random matrices*, PhD thesis, MIT, 1989, math.mit.edu/~edelman/publications/eigenvalues_and_condition_numbers.pdf. **Opened** (author's copy), Theorem 3.2, Corollary 3.1 and eq. (3.10), pp. 36–37.

**[ER]** A. Edelman and N. R. Rao, *Random matrix theory*, Acta Numerica 14 (2005), 233–297, doi:10.1017/S0962492904000236. **Opened** in the author's copy, which is paginated 1–65, eq. (4.5). **Not opened**: the journal's typeset version.

**[I]** balacccpbule-ux, *mo-485413: Exact three-dimensional failure limit and a fixed-dimension large-power bound*, issue 182404 of github.com/lefttosolve2/open-math-agents, 2 December 2026, with a follow-up comment of the same date. **Opened**: the issue, its comments, the linked English READMEs and the Typst source of the linked Chinese manuscript. **Not reviewed**: the linked code and Lean files. None of the results was checked by us.

**[LTS]** *Does the failure probability of Bulatov's trace inequality vanish for large dimension?*, Left to Solve, lefttosolve.com/p/mo-485413-large-power; proposed by EternalNeww, Lean statement by cenyejinxi. **Opened** 25 December 2026.

**[MO1]** Y. Bulatov, *Trace inequality involving random projections*, MathOverflow question 485413, January 2025, mathoverflow.net/questions/485413. **Opened** 25 December 2026 (question and comments; no answers posted).

**[MO2]** Y. Bulatov, MathOverflow question 475439, on the spectrum of the same product for large $d$, mathoverflow.net/questions/475439. **Opened** (question and answers).

**[MO3]** MathOverflow question 484873, mathoverflow.net/questions/484873. **Opened** (question and answers, including the answer by Xiangxiang Xu).

**[Mu]** R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982. A standard textbook source for (4), cited as such in [ER]. **Not opened**, so we give no theorem number. The fact itself is in [E, eq. (3.10)], which we did open.

**[PR]** Pull request 297321 of github.com/lefttosolve2/open-math-agents, the proposal of the problem [LTS], with its reviews. **Opened**. The objection and the simulations reported there were not checked by us.

**[V]** R. Vershynin, *Introduction to the non-asymptotic analysis of random matrices*, arXiv:1011.3027v7; Chapter 5 of: Compressed Sensing, Theory and Applications (Y. Eldar and G. Kutyniok, eds.), Cambridge University Press, 2012. **Opened** (arXiv version), Theorem 5.32 and Proposition 5.34. **Not opened**: the printed book.
