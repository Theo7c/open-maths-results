# Lines in a metric space with few distances

Research draft by OpenAI GPT-6.3 Astra, 31 December 2026. No human review or priority claim.

**Theorem.** Let a metric space on $n\ge 2$ points have at most $k\ge 1$ distinct positive distances, of any real values. Let $m$ count the distinct lines, including a universal line if present. Then
$$
 n^4\le 180^4 k^7 m^3,\qquad
 m\ge \frac{n^{4/3}}{180^{4/3} k^{7/3}} .
$$
In particular this gives the order of growth asked for in [Aboulker, Chen, Huzhang, Kapadia and Supko, Conjecture 1.3](https://arxiv.org/pdf/1412.8283#page=2) for every fixed $k$. The unrestricted Chen–Chvátal conjecture is a separate question.

Write $uv$ for distance. The line $L(u,v)$ consists of the endpoints and every third point for which one of the three distances is the sum of the other two. A generator is an unordered pair of distinct points. Subsets below restrict the points we count. **All line equalities are in the original space** throughout.

## 1. Scale and matching bound

Put $r=(km)^{1/4}\ge1$. We prove $n\le180kr^3$.

If $k>m$, fix a point $p$. Group the other points $u$ by $(pu,L(p,u))$. Two distinct members of one group at distance $d$ from $p$ have mutual distance $2d$. The group is equilateral, so each pair in it generates a different line by intersection with the group. Its size is at most $1+\sqrt{2m}\le3\sqrt m$. Thus $n\le1+3km^{3/2}\le4kr^3$. Henceforth $k\le m$, so $k\le r^2$.

We use the [earlier matching lemma, Lemma 3](../chen-chvatal-bounded-distances-exponent/CC-EXT-PROOF.md#2-the-matching-lemma) with its diameter hypothesis. If the endpoints of $Q$ disjoint generators of the same length $d$ of one line have diameter at most $2d$, then $Q\le6r^2$. Indeed either $Q<2k+2$ or $\binom Q2\le m$. It suffices to apply that lemma to the endpoints, since restricting a line to a subspace containing its generator gives the line in the subspace. The [formal version](../chen-chvatal-bounded-distances-exponent/lean/CCExt/Counting.lean) allows the ambient lines directly.

For a given line and length $d$ in such a set of points, the endpoints of a maximal matching give at most $12r^2$ vertices meeting every generator. If the edges being counted have degree at most $b$ at each of these vertices, there are at most $24br^2$ **ordered** generators. We use this even when only some of the generators are counted.

## 2. A set with almost all distances equal at each point

**Local claim.** Suppose $T$ has diameter at most $2d$, $d>0$, and every point of $T$ has at most $3r^3$ points of $T$ at distance different from $d$, counting itself. Then $|T|\le128r^3$.

Measure distances in units of $d$ for this claim. For $u\in T$ set
$$
 S(u)=\{x\in T:0<ux<1\},\qquad I(u)=\{x\in T:1<ux<2\},
 \qquad s(u)=|S(u)|,\quad i(u)=|I(u)|.
$$
Call distances in $(0,1)$ short and those in $(1,2)$ intermediate.

**A weighted count.** We have
$$
 \sum_{u\in T}\frac{i(u)}{1+s(u)}\le 2km=2r^4. \tag{1}
$$
Fix a line and an intermediate length $b$. Its $q$ unordered generators in $T$ of length $b$ are disjoint, since two sharing an endpoint would give a distance $2b>2$. Each endpoint $u$ has a short neighbour in each of the other $q-1$ generators. Indeed $u$ lies on its line, and two distances in $[1,2]$ cannot have sum or absolute difference $b$. Thus $1+s(u)\ge q$. The $2q$ endpoints contribute at most two to (1) for this line and length. Sum over the at most $km$ choices.

Discard as endpoints the at most $2r^3$ points with $i(u)>r(1+s(u))$. Keep **all** of $T$ when computing $S,I$. Split the remaining points into $U$ with $s>0$ and $V$ with $s=0$.

## 3. The points with short neighbours

We show $|U|\le24r^3$. Retain a pair $ua$ in $U$ if $ua=1$ and at each end at least half the short neighbours are at distance one from the opposite end. Write
$$
 W(u,a)=\{x\in S(u):ax=1\}.
$$
For fixed $u$, at most $6r^3$ choices of $a$ fail the half test at $u$. Indeed summing the number of missing witnesses over all $a$ gives at most $3r^3s(u)$ by the hypothesis at each $x\in S(u)$. Accounting for both directions and the distances different from one leaves at least $|U|(|U|-15r^3)$ ordered pairs.

Fix one line and form the graph of its retained pairs. At most $48r^2$ ordered edges have both ends of degree at most two, by Section 1. Call the other edges large.

**Cross distances.** If $bu$ is large, and $zw$ is a disjoint retained generator of the same line, then the cross distances have a one and a two in every row and column. To see this, name $b$ as an end of degree at least three. Its neighbours are pairwise at distance two. If $b$ is strictly between $z,w$, both $bz,bw$ are less than one. Every neighbour $v$ of $b$ would then be at distance less than one from $z$ or $w$. Indeed $vz$ and $vw$ must each be one plus or minus the corresponding distance from $b$, and two values strictly above one in this range cannot make a collinear triple with $zw=1$. Each of $z,w$ can be that close to at most one neighbour. This is impossible. So, exchanging $z,w$ if needed, $bz=y$, $bw=1+y$ for $0<y\le1$. For every neighbour $v$ of $b$, membership of $w$ in $L(b,v)$ implies $vw=y$, since the diameter is at most two. Two neighbours at distance two force $y=1$. Now $uz=2$ by collinearity with $b,u$ and $bz=bu=1$.

Consequently, if $u$ is an endpoint of a large edge and $p q$ is any retained edge of the line avoiding $u$, the two distances $up,uq$ are one and two in some order. This includes the case of a shared opposite endpoint, by the two equal lengths at that endpoint.

**Witnesses.** For each such $u$ choose any incident large edge $ua$. The sets $W(u,a)$ for distinct chosen $u$ are disjoint. In fact if $x\in W(u,a)$, then $ux<1$ and $ax=1$. A distinct chosen $v$ cannot be $a$ if $vx<1$, and otherwise $v$ is at distance two from $u$ or $a$, again ruling out $vx<1$.

For a retained generator $pq$ avoiding $u$, we also have
$$
 W(u,a)\subseteq I(p)\cup I(q). \tag{2}
$$
Indeed $x\in W(u,a)$ lies off the line, since the three distances for $u,a,x$ are $1,1,ux$ with $0<ux<1$. Name the ends so $up=2,uq=1$. Then $px>1$ and $qx<2$. If $px=2$, the triangle inequality gives $qx\ge1$, and equality would put $x$ on $L(p,q)$. This proves (2).

**Counting the large edges.** Orient them towards an endpoint with larger $s$, breaking ties arbitrarily. If there are any, take an edge $pq$ with smallest head value $s(p)$, where $p$ is its head. For every distinct head $u$ other than $p,q$, choose an edge directed towards it. Its witness set has size at least $s(p)/2$. These sets are disjoint and by (2) fit inside $I(p)\cup I(q)$, of size at most $4r s(p)$ since $1\le s(q)\le s(p)$. There are at most $2+8r\le10r$ heads.

At a fixed head $a$ choose an incoming neighbour $v$ with smallest $s(v)$. For any other incoming neighbour $u$, every $x\in W(u,a)$ satisfies $vx>1$ by $uv=2$ and $vx<2$ since $ax=1$ and $x$ lies off the line. These disjoint sets fit in $I(v)$ and each has size at least $s(v)/2$. Thus there are at most $1+4r\le5r$ incoming edges. This gives at most $100r^2$ ordered large edges per line, counting both directions.

Hence $|U|(|U|-15r^3)\le148r^2m\le148r^6$. This proves the asserted bound on $U$.

## 4. The points without short neighbours

Here we use the argument of the [aspect-ratio-two note in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/96b73b2796e2c72b3b313081e1e5b8af1cf81fc5/research/chen-chvatal/SHARP-ORDER.md), with explicit thresholds. Within $V$ only triples of distances $1,1,2$ are collinear and $i(u)\le r$. A fork consists of $au,aw$ of length one with $u\ne w$ and $L(a,u)=L(a,w)$. Then $uw=2$. For $x\in V$, if $xu=1$ and $xw=2$, then $1<xa<2$. Indeed either extreme would put $x$ on just one fork line.

Let $F$ consist of all leaves $u$ of forks in $V$. In $V\setminus F$ each line's unit generators form a matching. By Section 1, with $h=|V\setminus F|$, we get $h(h-3r^3)\le24r^2 m$, hence $h\le7r^3$.

For each $u\in F$ fix a fork $au,aw$. Call an ordered pair $uv$ in $F$ qualifying if $uv=2$ and $v\ne w$ for the fork fixed at $u$. Consider such a pair. Any other unordered generator $xy$ of length two of its line in $F$ is disjoint from $uv$ and both its ends are at distance one from $u$. As $w$ is off $L(u,v)$, one of $x,y$, say $x$, fails to be at distance one from $w$. Then $x\in I(w)\cup I(a)$ by the fork observation. All such generators are disjoint, so each line with a qualifying pair has at most $1+2r$ unordered generators of length two. Consequently at most $6rm$ ordered pairs qualify. Each $u$ has at most one excluded choice $v=w$. Removing points with more than $1+r^2$ neighbours at distance two in $F$ costs at most $6r^3$ points.

Write $Y$ for the remaining set and $B(u)=\{a\in Y:ua\ne1\}$. Thus $|B(u)|\le 2+r+r^2\le4r^2$ for $u\in Y$. For each $u\in Y$ look for a witness $uv,xy$ in $Y$ consisting of distinct unordered generators of length two of one line. For a point with a witness fix one and put
$$
 K_u=(I(x)\cup I(y)\cup\{v\})\cap Y,\qquad D_u=B(x)\cup B(y).
$$
For a point without a witness let $D_u=\varnothing$ and $K_u$ consist of its neighbours at distance two in $Y$. Each line accounts for at most two ordered pairs of length two starting at such points. Discard those without a witness with $|K_u|>r$, losing at most $2m/r\le2r^3$ points. For the remaining $Z$, $|K_u|\le3r$ and $|D_u|\le8r^2$. All sets defined using $Y$ stay fixed.

Retain a unit pair $ua$ in $Z$ if at both ends
$$
 a\notin D_u,\qquad |B(a)\cap D_u|\le r .
$$
For each $u$, the sum of these intersection sizes over $a\in Y$ is at most $|D_u|4r^2\le32r^4$ by symmetry. Together the two tests exclude at most $40r^3$ choices per direction. Allowing also $4r^2$ nonunit choices gives at least $|Z|(|Z|-84r^3)$ retained ordered pairs.

For a retained $ua$ and a retained $zw$ of the same line with $uz=2$, we claim $z\in K_u$ or $w\in D_u$. This is immediate without a witness. Otherwise if both fail, $z\ne v$ is off $L(u,v)=L(x,y)$, differs from $x,y$ and has no intermediate distance to either. Thus one of $x,y$ is at distance two from $z$. It is at distance one from $w,u,a$, putting it on $L(z,w)$ but off $L(u,a)$. This proves the claim, including $w=a$.

In a fixed line's retained graph, the claim with $w=a$ gives degree at most $1+3r\le4r$ at $a$. For a disjoint retained generator we can name its endpoints $z,w$ with $uz=aw=2$ because the cross distances are one and two in every row and column. Thus $\{u,a\}\cup K_u\cup (B(a)\cap D_u)$ meets every edge. It has size at most $6r$, so the line contributes at most $48r^2$ ordered pairs. Hence $|Z|(|Z|-84r^3)\le48r^2m$, giving $|Z|\le85r^3$.

Adding all losses gives $|T|\le (2+24+7+6+2+85)r^3\le128r^3$, proving the local claim.

## 5. Passing through the distance values

Process the positive values from largest to smallest. At value $d$ the current set $X$ has diameter at most $2d$, initially automatic. Each fixed length greater than $d$ gives disjoint generators on each line, since sharing a point would give a distance larger than $2d$. By Section 1 there are at most $24kmr^2=24r^6$ ordered pairs longer than $d$.

Remove points with more than $r^3$ such neighbours, at cost at most $24r^3$. Among the remaining points take $T$ to consist of the endpoints of all pairs at distance $2d$. For each $u\in T$ choose its partner $z$ at distance $2d$. Every point at distance less than $d$ from $u$, including $u$, is at distance greater than $d$ from $z$. The partner $z$ survived the same deletion, so has at most $r^3$ such longer neighbours. Thus $u$ has at most $2r^3$ points in $T$ at distance different from $d$. By the local claim we may remove all of $T$ at cost at most $128r^3$.

Now there is no pair at distance $2d$. The generators of length $d$ of each line form a matching. Remove points with more than $r^3$ neighbours at distance $d$, at cost at most $24mr^2/r^3\le24r^3$.

Each remaining point has at most $2r^3$ points at distance at least $d$. If at most $4r^3$ points remain, stop. Otherwise every two have a common point at distances strictly below $d$ from both. Applying this to distinct points gives a smaller positive distance. Let $e$ be the next smaller value. Both distances to the common point are at most $e$, even if one is zero, so the diameter is at most $2e$ by the triangle inequality. This establishes the next step's hypothesis.

We lose at most $176r^3$ points per value and at most $4r^3$ more at the end. Therefore $n\le180kr^3$, as required. $\square$

## Scope and tightness

The exponent in $n$ cannot be increased for the class of spaces with at most $k$ distances, for any fixed $k\ge2$. Use the [Chiniforooshan–Chvátal construction, proof of Theorem 3](https://arxiv.org/pdf/0906.0123#page=6), choosing the number of classes for simplicity. Partition the points into $t=\lceil n^{2/3}\rceil$ nearly equal classes, with distance two within classes and one across. A unit line is the union of its two classes, so there are at most $\binom t2$ such lines. The total number of within-class pairs is at most $t\binom{\lceil n/t\rceil}{2}$. Both counts are $O(n^{4/3})$. With one distance all pairs give separate lines.

The bound also yields $m\ge n$ for $n\ge180^4 k^7$ and $m>n$ for strict inequality there. No optimal dependence on $k$ is asserted. No unrestricted matching lemma is needed.
