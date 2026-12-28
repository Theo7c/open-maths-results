# P-matrix interpolation for two vectors

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed, not Lean-verified. Novelty and priority are not established.

For every $n\ge2$, let $X,Y\in\mathbb R^{n\times2}$, with $X$ of rank two. If for each nonzero $c\in\mathbb R^2$ some $i$ has $(Xc)_i(Yc)_i>0$, then there is a real P-matrix $A$ with $AX=Y$. For rational data the construction can use rational entries. Necessity follows from the Fiedler–Pták characterization quoted in Pinkus, §5.

Write $x_i,y_i$ for the row forms. On the projective circle $\mathbb R/\pi\mathbb Z$, parameterized by $c(t)=(\cos t,\sin t)^T$, put $I_i=\{[t]:x_i(c(t))y_i(c(t))>0\}$. When the forms are independent, their two distinct zero lines split the circle into two arcs and the product is positive on exactly one of them. When the forms are proportional, the positive set is either empty or the circle with one point removed. This includes the empty case if either form is identically zero. The condition says these arcs cover the circle.

Select an inclusion-minimal subcover and renumber it $1,\dots,m$; here $m\ge2$, as no $I_i$ is the whole circle. Choose lifts $I_i=(a_i,b_i)\bmod\pi$, with $a_i<b_i\le a_i+\pi$. An arc starting at the same point as another is contained in it, so all starts are distinct. Index the lifts with $a_1<\cdots<a_m<a_1+\pi$ and extend the indexing periodically, $a_{i+m}=a_i+\pi$, $b_{i+m}=b_i+\pi$. For consecutive indices on this real line, $b_i<b_{i+1}$, since otherwise their lifted intervals would give containment on the circle. The point $a_{i+1}$ has to belong to some lifted interval starting strictly before it, and $b_i$ is the largest end of those intervals. Hence

\[
 a_i<a_{i+1}<b_i\le a_i+\pi.
\]

For each active pair, exchange $x_i$ and $y_i$ if needed so that $x_i$ vanishes at $a_i$. In the proportional case either choice works. Simultaneously change their signs if needed so that $x_i(c(t))=u_i\sin(t-a_i)$ and $y_i(c(t))=v_i\sin(b_i-t)$, with $u_i,v_i>0$. The latter sign follows because both forms have the same sign in the arc. These choices temporarily change both the prescribed input and output arrays.

The consecutive input row forms are independent because their zero lines differ. Write $y_i=\alpha_i x_i+\beta_i x_{i+1}$, where the subscript in this formula is cyclic, so $x_{m+1}=x_1$. Evaluate at $c(a_{i+1})$. There $x_{i+1}$ vanishes, $x_i$ is positive and $y_i$ is positive, so \(\alpha_i>0\). This uses $a_{m+1}=a_1+\pi$ for the last row. Evaluate at $c(a_i)$. There $y_i$ is positive if $b_i<a_i+\pi$, and zero if $b_i=a_i+\pi$. For $i<m$, $x_{i+1}(c(a_i))<0$, while $x_1(c(a_m))>0$. Thus $\beta_i\le0$ for $i<m$ and $\beta_m\ge0$.

On the $m$ active coordinates take a matrix with $\alpha_i$ on the diagonal and $\beta_i$ in entry $(i,i+1)$, cyclically. The only permutation term in a proper principal minor is the diagonal term: choosing any off-diagonal entry in a permutation forces the entire cyclic permutation. The full determinant is

\[
\prod_i\alpha_i + (-1)^{m-1}\prod_i\beta_i>0.
\]

This also holds for $m=2$ and when any $\beta_i=0$. The active matrix is therefore P. Use identity on the inactive diagonal block, zero in the active rows and inactive columns, and fill each inactive row's active block by expressing $y_i-x_i$ in the span of the active input forms. That span is the whole dual plane because there are at least two different starts. Every principal minor is the product of the two corresponding diagonal-block principal minors, so the resulting matrix $B$ is P and interpolates the transformed data.

Undo the simultaneous sign changes by diagonal sign conjugation and the renumbering by permutation conjugation, both preserving principal minors. To undo the input–output exchanges, write the resulting P-matrix graph as pairs $(u,v)$ with $v=Bu$. Swap $u_i,v_i$ in the exchanged coordinates to obtain pairs $(p,q)$. The map from $u$ to $p$ is invertible because its rows are those of $B$ on the exchanged set $J$ and those of the identity elsewhere. Its determinant is $\det B[J,J]>0$, or $1$ if $J$ is empty. Thus $q=Ap$ is a well-defined linear map. For every nonzero $p$, the corresponding $u$ is nonzero and

\[
\max_i p_i q_i = \max_i u_i v_i >0.
\]

The Fiedler–Pták characterization gives that $A$ is P. The transformed interpolation data on the graph become the prescribed data after the swaps, so $AX=Y$. Solving for the coefficients, filling the inactive block and exchanging coordinates use only rational linear systems when the given forms are rational.

**Computed (exact).** [check-p-two.py](checks/check-p-two.py) produced a rational interpolant for each of the 12 inconclusive numerical optimization cases in the bounded \(4,2\) rerun. In 40 integer samples at each \(n=2,3,4,5,6\), respectively 5, 15, 21, 30 and 30 samples satisfied the cover premise and all yielded an interpolant. The checker verifies \(AX=Y\) and all principal minors using rational arithmetic.

**Limit of the method.** The argument uses the circular order of the zero lines of row forms. In parameter dimension three their zero sets are projective lines. The cover is then by two-dimensional regions, and the proof gives no cyclic choice of two-term expansions or sufficient higher-dimensional substitute.
