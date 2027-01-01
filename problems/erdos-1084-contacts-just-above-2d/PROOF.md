# A uniform contact theorem just above twice the dimension

Draft of 31 December 2026 (SHA-256 `a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218`), published 1 January 2027 with only this paragraph changed. Lean checks and AI reviews came afterwards ([README](README.md), [earlier work](PRIOR-ART.md), which adds references not cited below). No human review and no priority claim. The statement after Theorem C about ranges with g(d)/√d → ∞ is a paper-only consequence, and the "obstructing constant √2" refers to the particular dimensions built in §8.

## Statement

For a finite set of points in Euclidean $d$-space separated by distances at least $1$, a **contact** is an unordered pair at distance $1$. Write $f_d(n)$ for the largest possible number of contacts among $n$ points. This is the minimum-distance quantity $m_d(n)$ of [Erdős, 1975, §2, p. 102](https://renyi.hu/~p_erdos/1975-25.pdf#page=4), in the notation of [problem 1084](https://www.erdosproblems.com/1084). We study a range with growing dimension. The question for fixed $d\ge3$ and $n\to\infty$ remains open in general.

**Theorem A.** For integers $j\ge4$ and $d\ge4096(j+2)^2$, set
\[
U=2d(d-1)+jd+\binom j2.
\]
Then
\[
 f_d(2d+j)=
 \begin{cases}
 U & \text{if }d+1\text{ is an odd square},\\
 U-j & \text{otherwise}.
 \end{cases}
\]
Every maximizer contains a unique set congruent to $\{\pm e_k/\sqrt2:1\le k\le d\}$.

The formula for each fixed $j$ and unspecified sufficiently large $d$ was already claimed by [Bitmatico, Theorems 1–2, 23 December 2026](https://www.erdosproblemaday.com/submission/ph3hus). The proposed advance is a proved, explicit quadratic dimension threshold, allowing $j$ up to $\sqrt d/64-2$, and a more general structural statement. The proof below is self-contained apart from standard linear algebra and elementary finite field facts. The constant 4096 is a sufficient condition. No optimality for that constant or the exponent of the range is asserted.

**Theorem B.** Suppose $s,j$ are integers with $s\ge j+1$ and $j\ge4$, $d\ge4096s^2$, and $P$ has $2d+j$ points as above, with at most $sd$ noncontacts. There is a sphere of radius $1/\sqrt2$ containing all but $i$ points, with
\[
 j\le i\le s-1,\qquad
 \#\{\text{noncontacts}\}\ge (i+1)(d+j-i).
\]
On this sphere there are at least $d-2(i-j)$ mutually orthogonal antipodal pairs, where directions are measured from its center. Its points in $P$ are exactly those having fewer than $d/2$ noncontacts. In particular, if $s=j+2$ and the number of noncontacts is strictly below $(j+2)(d-1)$, then $i=j$ and the sphere contains a regular cross-polytope with $2d$ vertices.

## 1. The distance matrix and two elementary tests

Use the noncontact graph $H$ on $P$. Write $k_x$ for the number of noncontacts of $x$ in the **original** set. On any subset use the real symmetric matrix $N$ with $N_{xx}=0$ and $N_{xy}=\|x-y\|^2-1$ for $x\ne y$. Thus $N$ is nonnegative and supported on $H$. As in the [near-cross-polytope work by backlands420](https://github.com/backlands420/erdos-1084-near-cross-polytope/blob/main/PROOF.md) and Bitmatico, for the point matrix $X$ and $a_x=\|x\|^2$,
\[
 I-N=\mathbf1\mathbf1^T-a\mathbf1^T-\mathbf1a^T+2XX^T.
\]
Consequently $\operatorname{rank}(I-N)\le d+2$ and $N\preceq I$ as a quadratic form on $\mathbf1^\perp$. The latter assertion also holds for $tN$ when $0\le t\le1$. There is at most one eigenvalue above $1$.

**Local test.** If a subset $S$ has at least $d+2$ common contacts outside $S$, then $I-N[S]$ is positive semidefinite. In particular this holds whenever
\[
 \sum_{x\in S}(k_x+1)\le d
\]
under the assumptions of Theorem B. Indeed that sum bounds the union of the closed noncontact neighborhoods. If the form were negative somewhere, taking absolute values and normalizing would give weights $b\ge0$ of sum $1$ with $b^T(I-N[S])b<0$. At $c=\sum b_x x$ the weighted mean squared distance is
\[
 V=\sum b_x\|x-c\|^2=\tfrac12\sum b_x b_y\|x-y\|^2
   =\tfrac12(1-b^T(I-N[S])b)>\tfrac12.
\]
A common contact $z$ has $\|z-c\|^2=1-V<1/2$. The centered common contacts therefore have strictly negative pairwise inner products. At most $d+1$ vectors in $\mathbb R^d$ can do that. In an affine dependence, move the negative coefficients to the other side. The two nonempty positive combinations would be equal yet have strictly negative inner product.

We also use $(\operatorname{tr}M)^2\le\operatorname{rank}(M)\|M\|_F^2$ for any real symmetric matrix, by Cauchy–Schwarz on its nonzero eigenvalues. $\|M\|_F^2$ denotes the sum of squared entries.

## 2. A bound after deleting high-degree vertices

Put $q=\sqrt{s}$, so $q\ge\sqrt5$, and discard vertices with $k_x>T=d/(8q)$. The remaining size $p$ satisfies
\[
 p\ge2d+j-16q^3\ge1.99d,
\]
since $\sum k_x\le2q^2d$ and $d\ge4096q^4$. Use $N$ for the remaining principal matrix.

**Claim 1.** $\lambda_{\max}(N)<2q$.

For $A=tN$, $0\le t\le1$, let $L=\lambda_{\max}(A)$, $v$ a real unit eigenvector for $L$, and $\gamma=(L-1)_+(L+1)^2$. Spectral decomposition gives
\[
 (A-I)(A+I)^2\preceq \gamma vv^T.
\]
Taking diagonals and using $A_{xx}=0$, $(A^3)_{xx}\ge0$, gives $(A^2)_{xx}\le1+\gamma v_x^2$. For $u=\mathbf1/\sqrt p$, Cauchy–Schwarz on each row gives
\[
 \|Au\|^2\le \frac1p\sum_x k_x(A^2)_{xx}
 \le (2q^2d+T\gamma)/p. \tag{1}
\]
Decompose $v=\alpha u+z$ with $z\perp u$. Then
\[
 L\le \|z\|^2+\langle Au,\alpha^2u+2\alpha z\rangle
 \le 1+\frac{2}{\sqrt3}\|Au\|,
\]
since $4\alpha^2-3\alpha^4\le4/3$. If $L=2q$ then $\gamma<10q^3$, so (1) gives $\|Au\|^2\le(3.25/1.99)q^2$. But $1/\sqrt5+(2/\sqrt3)\sqrt{3.25/1.99}<2$. This rules out $L=2q$. As $t$ goes from $0$ to $1$, $L=t\lambda_{\max}(N)$, proving the claim.

**Claim 2.** $F=\|N^2-I\|_F^2\le120q^4$.

Apply the rank inequality to $I-N$ to obtain
\[
 D=p-\operatorname{tr}N^2\le2p-p^2/(d+2)\le32q^3.
\]
Indeed, if $p>2(d+2)$ the expression is negative. Otherwise it is at most $2(2d+4-p)\le32q^3$ because $j\ge4$. Now take $t=1$ in Claim 1. Every eigenvalue $\lambda$ satisfies $|\lambda|\le L$ by nonnegativity of $N$ (replace a test vector by its absolute value). Including multiplicities,
\[
 \sum_{\lambda\le1}(1-\lambda)(1+\lambda)^2
 =D-\operatorname{tr}N^3+\gamma\le D+\gamma.
\]
For these eigenvalues multiply each summand by $1-\lambda\le1+L$. The possible remaining eigenvalue contributes $(L-1)_+\gamma$ to $F$. Thus
\[
 F\le(1+L)D+2L\gamma\le
 [32(2+1/\sqrt5)+40]q^4 <120q^4. \tag{2}
\]
The first inequality also holds for $L<1$, when $\gamma=0$. In the second inequality the positive upper bound on $D$ is substituted before bounding $1+L$.

## 3. Many disjoint pairs

Join two remaining points by a heavy edge when $N_{xy}>3/4$. Write
\[
 r_x=\sum_y N_{xy}^2,\qquad
 b_x=(1-r_x)^2+r_x^2-\sum_y N_{xy}^4.
\]
Then $\sum_x b_x\le F$. The first terms are the diagonal contribution to $F$. The other terms sum to $\sum_{y\ne z}\sum_x N_{xy}^2N_{xz}^2$, at most $\sum_{y\ne z}(N^2)_{yz}^2$ because all entries are nonnegative.

A vertex with no heavy edge has
\[
 b_x\ge 1-(2+9/16)r_x+2r_x^2
 \ge1-(2+9/16)^2/8>1/6.
\]
A vertex with $\ell\ge2$ heavy edges has $b_x\ge\ell(\ell-1)(9/16)^2\ge(\ell+1)/6$. Delete the isolated vertices of the heavy graph, and every vertex of heavy degree at least two together with its heavy neighbors. At most $6F$ vertices are lost. Every remaining component is an isolated edge.

Keep only pairs for which both endpoints have $k_x+1\le\sqrt d/2$. At most $2sd/(\sqrt d/2-1)$ vertices violate this condition and each costs at most two points. Thus the number $Q$ of kept pairs satisfies
\[
 2Q\ge p-6F-\frac{4sd}{\sqrt d/2-1}
 \ge \left(1.99-\frac{720}{4096}-\frac{8}{64(1-2/320)}\right)d
 >1.68d. \tag{3}
\]
Here $\sqrt d\ge64s\ge320$. Write $w_i$ for the weight of pair $i$. The local test applied to its two endpoints gives $w_i\le1$.

## 4. One pair must have weight exactly one

Suppose all $3/4<w_i<1$. Restrict $I-N$ to the $2Q$ endpoints. On pair $i$ take the unit sum and difference vectors $(e_x\pm e_y)/\sqrt2$. Their diagonal entries become $\delta_i=1-w_i$ and $1+w_i$, with zero off-diagonal entry within the pair. For $i\ne h$ let $c_{ih}$ be half the sum of the four entries of $N$ between those pairs. The sum-to-sum entry is $-c_{ih}$, and all four transformed entries in that block have magnitude at most $c_{ih}$.

Fix $i$ and take its pair together with all pairs $h$ for which $c_{ih}>0$. There are at most $1+k_x+k_y\le\sqrt d-1$ pairs involved. Their endpoints have total closed neighborhood size at most $2(\sqrt d-1)\sqrt d/2\le d$. The local test therefore gives a positive semidefinite form on these pairs. Restrict it to their sum vectors. Test the resulting matrix on the vector with coordinate $1$ at $i$ and $c_{ih}/\delta_h$ on each other pair. The off-diagonal terms among those other pairs are nonpositive, so
\[
 \sum_{h\ne i}\frac{c_{ih}^2}{\delta_i\delta_h}\le1. \tag{4}
\]
Scale every sum and difference vector by the reciprocal square root of its diagonal entry. The resulting symmetric matrix $M$ has diagonal $1$ and unchanged rank. Its ordered off-diagonal block $(i,h)$ contributes at most
\[
 c_{ih}^2
 \left(\frac1{\delta_i}+\frac1{1+w_i}\right)
 \left(\frac1{\delta_h}+\frac1{1+w_h}\right)
 \le\frac{64}{49}\frac{c_{ih}^2}{\delta_i\delta_h}
\]
to $\|M\|_F^2$. Summing (4) gives
\[
 d+2\ge\operatorname{rank} M\ge
 \frac{4Q^2}{(2+64/49)Q}=\frac{98}{81}Q>d+2,
\]
by (3) and $d\ge320^2$. This contradiction yields a retained pair with squared distance $2$. Notice that only the small principal submatrices used for (4) need be positive semidefinite.


## 5. From the pair to a sphere

We use the sphere argument of backlands420 and [Bitmatico, §2, Step 3](https://www.erdosproblemaday.com/submission/ph3hus). Let $c$ be the midpoint of the exact pair. Its two points and every point touching both are at squared distance $1/2$ from $c$, by the parallelogram identity. Take *all* points of the original $P$ on that sphere as $Z$, and put $i=|P\setminus Z|$. Since the pair was retained, $i\le k_x+k_y\le\sqrt d-2$.

Now $I-N[Z]$ is twice the Gram matrix of the vectors $x-c$, hence positive semidefinite of rank at most $d$. It splits into blocks indexed by the components of $H[Z]$. Each singular block has nullity one and a strictly positive kernel vector. To see this, replace any nonzero kernel vector by its coordinatewise absolute value. The quadratic form can only decrease, so positivity of the form puts this new vector in its kernel. A zero coordinate would force zeros along every incident edge and then throughout the connected block. Two independent kernel vectors would admit a nonzero linear combination vanishing in one coordinate, which was just excluded.

There are consequently $a\ge |Z|-d=d+j-i$ singular components, each with at least two vertices. Thus $2a\le |Z|$, giving $i\ge j$. Normalize each positive kernel vector to weights of sum one. The corresponding weighted mean of its component is $c$, by the Gram representation. A point touching the whole component must then satisfy $1=\|z-c\|^2+1/2$, so it belongs to $Z$. Each outside point therefore misses at least one contact in every singular component. Each such component also has an internal noncontact. Thus, writing $m$ for the number of noncontacts,
\[
 sd\ge m\ge(i+1)a\ge (i+1)(d+j-i). \tag{5}
\]
The last function is strictly increasing on $0\le i\le\sqrt d$ in our range. At $i=s$ it exceeds $sd$ since $d>(s+1)(s-j)$. Hence $i\le s-1$.

There are at most $|Z|-2a\le i-j$ vertices in excess of two per singular component. Thus at least $3a-|Z|\ge d-2(i-j)$ components are singular pairs. Each gives antipodes, and distinct pairs are orthogonal by the Gram matrix. A component of $H[Z]$ has at most $2+i-j$ vertices. Hence a point of $Z$ has at most $1+2i-j<d/2$ noncontacts, whereas an outside point has at least $a\ge d+j-i>d/2$. This proves the graph characterization.

With $s=j+2$, if $m<(j+2)(d-1)$, equation (5) excludes $i=j+1$ and gives $i=j$. All $2d$ points of $Z$ form the regular cross-polytope. Any such cross-polytope has only one internal noncontact per vertex, so its vertices have total noncontact degree at most $j+1<d/2$ apiece. All must belong to $Z$. This proves Theorem B and uniqueness in this case.

## 6. The maximum once the cross-polytope is present

This section gives the contact count of [Bitmatico, §§3–4](https://www.erdosproblemaday.com/submission/ph3hus), with a shorter arithmetic argument for the obstruction in Lemma 5 there. Multiply all coordinates by $\sqrt2$ and translate and rotate to put the cross-polytope at $\{\pm e_k\}$. Contacts now have squared distance $2$.

For another point $z$, let $g=\max_k|z_k|$. The distance condition gives $\|z\|^2\ge1+2g$, with equality if $z$ touches any vertex. In the equality case $z$ touches exactly one vertex for each coordinate of absolute value $g$. Hence at most $d$ cross-polytope contacts are possible, and $U$ is an upper bound. Put $r=\sqrt{d+1}$.

* A **full** point, with $d$ such contacts, is a sign vector divided by $r-1$.
* A point with $d-1$ such contacts has the form $g(\pm1,\ldots,v,\ldots,\pm1)$ with one exceptional coordinate $v\in(-1,1)$, where $q_0=\sqrt{d+v^2}$ and $g=1/(q_0-1)$.

Two full points touch only if their signs differ in $(r-1)^2/2$ coordinates. Integrality first forces $r$ rational and therefore integral, then odd. We now suppose $d+1$ is not an odd square.

**The three-point obstruction.** Two points with $d-1$ cross-polytope contacts touching the same full point cannot touch each other.

Reflect coordinates to make that full point positive everywhere. If $t$ of the regular signs of one of the other points are negative, contact with the full point is equivalent to
\[
 q_0-v+r=d+1-2t=:A.
\]
This follows from the required inner product $1/(q_0-1)+1/(r-1)$. As $v$ runs from $-1$ to $1$, $q_0-v$ decreases strictly from $r+1$ to $r-1$. The open interval $(2r-1,2r+1)$ contains at most one integer of the specified parity. Both points therefore have the same $v,q_0$ and
\[
 \alpha=q_0-v=A-r,\qquad q_0+v=d/\alpha.
\]
If their exceptional coordinates differ, writing $\sigma\in\{-2,0,2\}$ for the sum of the two signs opposite these coordinates, and $h$ for the number of sign mismatches elsewhere, contact requires $2q_0-\sigma v=d-2h$. If the exceptional coordinate is the same, contact requires $(q_0-1)^2=2h$.

When $r$ is irrational, both $\alpha$ and $d/\alpha$ are irrational. Also
\[
 q_0=\frac A2\left(1+\frac d{A^2-r^2}\right)
     +\frac r2\left(\frac d{A^2-r^2}-1\right).
\]
The constant term is rational and greater than $1$. The coefficient of $r$ is rational and strictly negative, since $A>2r-1$ gives $A^2-r^2>d$. Thus both $q_0$ and $(q_0-1)^2$ are irrational. This excludes every contact equation above.

When $r$ is integral it is even, $r>2$, and $A=2r$. Hence $q_0=r-1/(2r)$ and $v=-1/(2r)$. The number $2q_0-\sigma v$ lies in $(2r-1,2r]$ while $d-2h$ is odd. Also $q_0-1$ is rational and nonintegral, so its square cannot be integral. The obstruction follows.

Let $b$ of the $j$ added points be full. The loss from $U$ is at least $j-b+\binom b2\ge j-1$. If the loss were $j-1$, then $b=1$ or $2$, all nonfull points would have $d-1$ cross-polytope contacts, and every added pair other than two full points would touch. Since $j\ge4$, this contradicts the obstruction. The loss is therefore at least $j$.

## 7. Realizing the upper bounds for growing $j$

Here is a uniform supply of sign vectors. In the fixed-$j$ construction of Bitmatico, padding can require order $j^2$ spare coordinates beyond twice the desired Hamming distance. We instead combine two Hadamard orders.

**Sign lemma.** If $j\ge4$ and $h$ is an even integer with $h/2\ge 9j^2/8$, there exist $j$ sign vectors of length $2h$ whose pairwise Hamming distances are all $h$.

Take $a$ the least power of two at least $j$. Take $b=3^{2e+1}+1$ with $e\ge0$ minimal so $b\ge j$. Then $a<2j$, $b\le9j$, $a/4$ is a power of two, and $b/4$ is odd since $b\equiv4\pmod8$. There are Hadamard matrices of both orders, by the Sylvester doubling construction and [Paley's construction](https://mathworld.wolfram.com/PaleysTheorem.html). For completeness, doubling sends $H$ to $\left(\begin{smallmatrix}H&H\\H&-H\end{smallmatrix}\right)$ starting at $[1]$. For $Q=b-1$ let $\chi$ be the quadratic character of the finite field with $Q$ elements, extended by zero at zero. The matrix $C_{xy}=\chi(x-y)$ is skew-symmetric since $Q\equiv3\pmod4$. Its row sums vanish and $CC^T=QI-J$, with $J$ the all-ones matrix. For distinct rows $x,y$ the sum is $-1$ since $z\mapsto(x-z)/(y-z)$ takes the field minus $y$ bijectively to the field minus $1$. Border $C-I$ by a first row and first column of ones to obtain the matrix of order $b$.

Put $A_0=a/4$, $B_0=b/4$. Since these are coprime, choose $0\le t<A_0$ with $tB_0\equiv h/2\pmod{A_0}$. Then $tB_0<A_0B_0\le 9j^2/8\le h/2$, so $h/2=uA_0+tB_0$ for some $u\ge0$. Concatenate the first $j$ rows of $u$ copies of order $a$ and $t$ copies of order $b$. The length is $2h$ and row orthogonality gives the required distances.

**Odd square.** When $r$ is odd integral, use $h=(r-1)^2/2$, even. Apply the sign lemma and pad by constant signs to length $d$, possible since $2h=d+2-2r\le d$. Take the corresponding full points. Each pair touches and the total is $U$.

**All other dimensions.** Choose $\alpha$ with $\alpha-d/2\in2\mathbb Z$ in $(r-1,r+1)$. Such a point exists because the interval has length two and an endpoint in the progression would force $r$ integral and $d$ even, hence $r$ odd. Define
\[
 h=d/2-\alpha,\qquad q_0=(d/\alpha+\alpha)/2,\qquad
 v=(d/\alpha-\alpha)/2,\qquad g=1/(q_0-1).
\]
Then $q_0^2=d+v^2$ and $|v|<1$ since $r-1<\alpha<r+1$. The integer $h$ is even and $2h\le d-j$ since $2(r-1)\ge j$. In both constructions $h/2\ge d/4-(r+1)/2\ge d/8\ge9j^2/8$ in the stated range.

Pad the sign vectors by constant signs to length $d-j$. For each $1\le k\le j$ use its vector as the last $d-j$ coordinates, precede it by $j$ ones with the $k$th replaced by $v$, and multiply the entire vector by $g$. These $j$ points each have $d-1$ cross-polytope contacts. Between two of them the squared distance equals $g^2(4h+2(1-v)^2)=2$, using $q_0-v=\alpha$ and $q_0^2=d+v^2$. This realizes $U-j$.

Finally any configuration at least as good as the constructions has at most
\[
 \binom{2d+j}{2}-(U-j)=(j+1)d+j<(j+2)(d-1)
\]
noncontacts. Theorem B with $s=j+2$ forces the unique cross-polytope used in §6, so the upper bounds apply to a maximizer. This proves Theorem A.

## 8. Why the order of the range cannot be enlarged

**Theorem C.** For each power of two $s\ge16$, put
\[
 d=(s^4+s)/2+1,\qquad j=s^2+4=\lfloor\sqrt{2d}\rfloor+4.
\]
Then
\[
 f_d(2d+j)\ \ge\ U+\tfrac12(s^4-8s^3-s^2-6s-20)> U .
\]
Here $U$ is the unrestricted count allowed by the presence of a regular $d$-dimensional unit-edge cross-polytope, as in Theorem A. Thus the formula itself fails along this sequence. No uniform range $4\le j\le g(d)$ with $g(d)/\sqrt d\to\infty$ can work. Theorems A and C leave a gap between the sufficient constant $1/64$ (up to rounding and an additive shift) and the obstructing constant $\sqrt2$. They do not locate the first failing $j$ in each dimension.

The construction uses standard unitary polarity incidence, then a real bilinear form and two families of added points. For background on the looped incidence matrix see [Tait and Timmons, §1](https://arxiv.org/pdf/1601.05058#page=2) and on unitary polarity graphs see [Mattheus and Pavese, §1](https://arxiv.org/pdf/1710.09131). We verify all finite-geometric identities needed here.

### 8.1 Two families in a projective plane

Let $K=\mathbb F_{s^2}$, $k=\mathbb F_s$, $\bar x=x^s$, $N_0(x)=x\bar x$ and $\operatorname{Tr}_0(x)=x+\bar x$. The trace takes every value in $k$ exactly $s$ times since it is a nonzero $k$-linear functional. The norm has one preimage of $0$ and $s+1$ of each nonzero value by cyclicity of $K^\times$.

Take the $v=s^4+s^2+1$ projective points $p=(x:y:z)$ over $K$. Let $A_{pp'}$ be $1$ if
\[
 x\bar x'+y\bar z'+z\bar y'=0
\]
and $0$ otherwise, including diagonal entries. This is a symmetric incidence matrix. The form is nonsingular, hence the polar lines of distinct points are distinct. Each line has $s^2+1$ points and two lines meet in one point. Thus
\[
 A\mathbf1=(s^2+1)\mathbf1,\qquad A^2=s^2 I+J.
\]

Write $H(p)=N_0(x)+y\bar z+z\bar y$. For $a\in k$ let the sets
\[
 U_a=\{H(p)=aN_0(z)\},\qquad V_a=\{H(p)=aN_0(y)\}
\]
be identified with their indicator vectors. The equations are invariant under projective rescaling. $U_0=V_0$ is the diagonal indicator $h$ of $A$. Each set $Z$ in either family has $u=s^3+1$ points and satisfies
\[
 AZ=(s+1)\mathbf1-sZ. \tag{6}
\]
Indeed $U_a$ has the single point $(0:1:0)$ at infinity, and in the chart $z=1$ there are $s$ choices of $y$ for each $x$. At $p=(b:c:1)$ the polar line excludes $(0:1:0)$ and has affine equation $y=\bar b x+\bar c$. Intersecting it with $U_a$ gives $N_0(x+b)=a+H(p)$ by characteristic two. This yields one point if $p\in U_a$ and $s+1$ otherwise. At $(0:1:0)$ only the point itself is counted. The polar of any other point at infinity fixes $x$ on the affine chart and also contains $(0:1:0)$. Swapping $y,z$ proves the assertion for $V_a$.

Distinct members of one family intersect in one point. For $a,b\ne0$,
\[
 |U_a\cap V_b|\le(s+1)^2. \tag{7}
\]
Neither $y$ nor $z$ can vanish at an intersection. Setting $z=1$ gives $N_0(y)=a/b$ and $N_0(x)=a+\operatorname{Tr}_0(y)$, proving (7).

### 8.2 A Euclidean space of the required dimension

On $\mathbf1^\perp$, the eigenvalues of $A$ are $\pm s$. Their multiplicities sum to $v-1$ and differ, positive minus negative, by
\[
 \frac{\operatorname{tr}A-(s^2+1)}s=\frac{u-(s^2+1)}s=s^2-s.
\]
Thus the negative eigenspace has dimension $r=(s^4+s)/2$. Put $F=sI-A$, $W=\operatorname{im}F$. On $W$ use the symmetric form
\[
 [x,y]=x^T(F|_W)^{-1}y.
\]
It has $r$ positive directions, with multiplier $1/(2s)$, and one negative direction $\mathbf1$, with multiplier $-1/(s^2-s+1)$. Equation (6) puts every $Z$ in $W$. Resolving along $\mathbf1$ and perpendicular to it gives
\[
 [\mathbf1,\mathbf1]=-(s^2+s+1),\quad [\mathbf1,Z]=-(s+1),\quad
 [Z,Z']=\frac{|Z\cap Z'|-(s+1)^2}{2s}. \tag{8}
\]
For the last identity use $v=(s^2+s+1)(s^2-s+1)$ and $u=(s+1)(s^2-s+1)$. Put $R=[Z,Z]=(s^2-s-2)/2$.

Set
\[
 D_p=\sqrt{s-h_p},\qquad
 w=(D_p)_p=\sqrt s\,\mathbf1-\varepsilon h,\qquad
 \varepsilon=\sqrt s-\sqrt{s-1}.
\]
For any $Z=U_a$ or $V_a$ with $a\ne0$ we have
\[
 \begin{split}
 \beta=-[w,w]&=s(s^2+s+1)-2\sqrt s\,\varepsilon(s+1)-\varepsilon^2R\ \ge s^3,\\
 B=-[w,Z]&=\sqrt s(s+1)-\varepsilon(s+2)/2,\qquad
 s^{3/2}\le B\le\sqrt s(s+1).
 \end{split}
\]
These estimates use $0<\varepsilon<1/\sqrt s$. In particular $B^2/\beta<2$.

The affine hyperplane $E=\{x\in W:[x,w]=1\}$ has Euclidean dimension $r$. Indeed $[w,w]<0$, so the form on its direction space $w^\perp$ is positive definite by the signature just computed. Distances in $E$ are measured by $[x-y,x-y]$. We use one additional Euclidean coordinate, so $E\times\mathbb R$ has dimension exactly $d$. In what follows contacts have squared distance $2$.

For each projective point take $(X_p,0)$, where $X_p=F e_p/D_p$. For every $b\in W$, $[X_p,b]=b_p/D_p$ since $F(F|_W)^{-1}b=b$. In particular $X_p\in E$, $[X_p,X_p]=1$ and $[X_p,X_{p'}]=-A_{pp'}/(D_pD_{p'})$ for $p\ne p'$. The original noncontacts are exactly the off-diagonal incidences.

### 8.3 Adding points

Take all $s-1$ sets $U_a$ with $a\ne0$, and six distinct sets $V_b$ with $b\ne0$. Give them signs $\sigma_Z=+1,-1$ respectively. Choose $t>1/B$ such that
\[
 (R+2)t^2+\frac{(tB-1)^2}{\beta}=1,\qquad \xi=(tB-1)/\beta. \tag{9}
\]
Such a root exists since the left side at $1/B$ is $(R+2)/B^2<1$ and it tends to infinity. Moreover
\[
 1<(R+4)t^2,\qquad 2(R+4)\le s^2, \tag{10}
\]
by $B^2/\beta<2$ and $s\ge16$.

Add the $s+5$ points
\[
 (Y_Z,\ \sigma_Z\sqrt2\,t),\qquad Y_Z=-t Z+\xi w .
\]
They lie in $E\times\mathbb R$ since $[Y_Z,w]=tB-\xi\beta=1$. For an original point, expanding with (9) gives
\[
 \begin{split}
 [X_p-Y_Z,X_p-Y_Z]+2t^2
 &=1+2tZ_p/D_p-2\xi+(R+2)t^2+2tB\xi-\beta\xi^2\\
 &=2+2tZ_p/D_p .
 \end{split}
\]
Thus each added point misses exactly $u$ original points. Two different added points in one family have squared distance $t^2(u-1)/s=s^2t^2>2$, by (8) and (10). For different families, (7)–(8) give $[Z,Z']\le0$ and the squared distance is
\[
 t^2(2R-2[Z,Z']+8)\ge 2(R+4)t^2>2.
\]
This checks every type of pair. Translate to a Euclidean origin and divide distances by $\sqrt2$.

### 8.4 Count

There are $v+s+5=2d+j$ points. The number of noncontacts is exactly
\[
 m=\frac{v(s^2+1)-u}{2}+(s+5)u+\binom{s+5}{2}.
\]
Since $\binom{2d+j}{2}-U=(j+1)d$, the surplus over $U$ is
\[
 (j+1)d-m=\tfrac12(s^4-8s^3-s^2-6s-20)>0
\]
for $s\ge16$. This proves Theorem C. The claimed obstruction is to extrapolating the formula beyond its proved range. It is not a counterexample to an assertion by Erdős.
