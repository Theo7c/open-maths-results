# Centrally symmetric planar convex bodies homothetic to a floating body are ellipses

*Work-in-progress proof note, 26 December 2026. AI-assisted; independently AI-reviewed, not human-peer-reviewed or Lean-verified. Novelty is not established; no priority is claimed. This proves only the centrally symmetric planar case of the catalogue conjecture.*

*Notice added 26 December 2026, after release: the same theorem was already public, with a proposed proof, in [a repository of A. Vázquez Velasco](<https://github.com/aadrianvv/kiwi-math-slopdrop/blob/af7a17066e2aec48f0e4e1a80a6aaf4683909334/research/floating-homothety-higher/PLANAR-ALL.md>) (commit dated 14 December 2026; no longer online on 28 December 2026). The introduction below was written without knowing this. See the [provenance](PROVENANCE.md#earlier-public-work-found-after-release). Nothing else in this manuscript was changed.*

**Abstract.** Let $K\subset\mathbb R^2$ be a centrally symmetric convex body, and suppose that its convex floating body $K_t$ is a homothetic copy of $K$ for a single $t\in(0,|K|/2)$. We prove that $K$ is an ellipse. No smoothness, closeness to a disk, smallness of $t$ or further symmetry is assumed. The proof restricts quadratic forms to $\partial K$ and follows their turning points along a segment of forms.

## 1. Introduction

For a convex body $K\subset\mathbb R^n$ and $0<t<|K|/2$, the convex floating body $K_t$ is the intersection of all closed half-spaces whose complements cut off volume at most $t$ from $K$ (Bárány–Larman [BL], Schütt–Werner [SW1]). Every floating body of an ellipsoid is homothetic to it. The homothety conjecture, which goes back to Schütt and Werner [SW2], asks whether homothety to a single floating body characterises ellipsoids.

**Theorem 1.** *Let $K\subset\mathbb R^2$ be a centrally symmetric convex body. If $K_t=x+\lambda K$ for some $0<t<|K|/2$, $\lambda>0$ and $x\in\mathbb R^2$, then $K$ is an ellipse.*

**What was known.** The item marked * is described from the introductions of [St3] and [WY], not from the original paper. The reference list says how far each source was read.

- Schütt–Werner* [SW2]: $K$ is an ellipsoid if $K_{t_j}$ is homothetic to $K$ with a common centre along a sequence $t_j\to0$.
- Stancu [St1, St2]: one sufficiently small $t<t_0(K)$ suffices, first for class $C^4_+$, then for $C^2_+$. Werner–Ye [WY] state this without smoothness assumptions, and treat all $t$ for the unit balls of $\ell_p^n$.
- Alfonseca, Nazarov, Ryabogin, Stancu and Yaskin [ANRSY]: in the plane the conjecture holds for origin-symmetric bodies close to the disk, with the neighbourhood depending on a compact interval $J\subset(0,1/2)$ containing $t/|K|$. Without central symmetry it fails: there are non-elliptic planar examples near the disk, with $t/|K|$ tending to $1/2$ and the symmetries of a regular polygon with an odd number of sides.
- Fish, Ryabogin, Sun and Yaskin [FRSY, Thm 5.2]: if $0\in\operatorname{int}K\subset\mathbb R^2$ and $K_t=\lambda(t)K$ for all $t$ in an open interval, then $K$ is an ellipse. For $n\ge3$ they treat smooth origin-symmetric bodies and intervals $(t_0,|K|/2)$ [FRSY, Thm 5.1].
- Zawalski [Z] studies related homothety questions between the bodies of flotation and buoyancy in the plane.
- Stancu [St3]: for a single arbitrary $t\in(0,|K|/2)$, the conjecture holds for centrally symmetric bodies of revolution in $\mathbb R^n$, $n\ge3$, and for centrally symmetric planar bodies with an axis of reflection.

Theorem 1 has the setting of the planar part of [St3], without the requirement of reflection symmetry, including reflection symmetry after an invertible affine change of coordinates. We make no claim of priority: the literature search behind this draft was limited. **Nothing is proved here for $n\ge3$.**

**Idea.** The chord cutting off area $t$ touches $K_t=\lambda K$ at its midpoint. So for a quadratic form $q$, the values of $q$ at the two ends of the chord differ by a positive multiple of the derivative of $q$ along $\partial K$ at the matching boundary point (equation (7)). This forces that derivative to change sign at each of its zeros whenever $q|_{\partial K}$ is strictly monotone between its two extrema per half turn. The square of a linear form has this property. The centred ellipse that osculates $\partial K$ at a point where its contact is no higher than second order does not. If $K$ is not an ellipse, joining the two by a generic segment gives a contradiction.

**Notation.** $w(a,b)=\det(a,b)$; $u(\theta)=(\cos\theta,\sin\theta)$, $v=u'$; a prime on functions of $\theta$ is $d/d\theta$. Translate $K$ so that $K=-K$; then $0\in\operatorname{int}K$. Let $h(\theta)=\max_{x\in K}x\cdot u(\theta)>0$. Since $K_t=-K_t$, we have $x=0$, that is, $K_t=\lambda K$.

## 2. Floating chords and their midpoints

For centrally symmetric $K$, that $K_t$ is strictly convex and that each cutting line supports $K_t$ at the midpoint of its chord is due to Meyer and Reisner [MR, Thm 3], in all dimensions; Meyer and Reisner’s Theorem 3(a), (b) and (d), pp. 334–335, establishes the corresponding statement in all dimensions; the original paper was checked from its publicly indexed text on 26 December 2026. The proof below is a planar version of the one in Stancu [St3, Sec. 2.1–2.3], included so that the argument can be read on its own.

For $|s|<h(\theta)$ let $L(\theta,s)>0$ be the length of the chord $K\cap\{x\cdot u(\theta)=s\}$. A line through $0$ halves $|K|$. So for $0<t<|K|/2$ there is a unique $a=a(\theta,t)\in(0,h(\theta))$ for which the cap $\{x\in K:x\cdot u(\theta)\ge a\}$ has area $t$. Let $m=m(\theta,t)$ be the midpoint of the chord $S=K\cap\{x\cdot u(\theta)=a\}$. By definition $K_t=\bigcap_\theta\{x\cdot u(\theta)\le a(\theta,t)\}$. Since $a$ is continuous in $\theta$ (shown below) and positive, $0\in\operatorname{int}K_t$.

**Lemma 2.** *Let $K=-K$ be a planar convex body and $0<t<|K|/2$. Then $a(\cdot,t)$ is $C^1$ and is the support function of $K_t$; $m=a\,u+a'v$; and the line $\{x\cdot u(\theta)=a(\theta,t)\}$ meets $K_t$ only at $m(\theta,t)$. In particular $K_t$ is strictly convex.*

*Proof.* **First variations.** For $f$ continuous on $K$ put $V_f(\theta,s)=\int_{K\cap\{x\cdot u(\theta)\ge s\}}f\,dx$. For $|s|<h(\theta)$ we claim
$$\partial_sV_f=-\int f\,d\ell,\qquad \partial_\theta V_f=\int f\,(x\cdot v)\,d\ell, \tag{1}$$
the integrals being over $K\cap\{x\cdot u(\theta)=s\}$. Fix $\theta$ and write $x=y\,v(\theta)+z\,u(\theta)$. The condition $x\cdot u(\theta+\varepsilon)\ge s'$ reads $z\ge\zeta:=s'\sec\varepsilon-y\tan\varepsilon$, so $V_f(\theta+\varepsilon,s')=\int\!\int_{z\ge\zeta}\tilde f\,dz\,dy$, where $\tilde f$ is $f$ extended by $0$. At $\varepsilon=0$, $s'=s$ we have $\partial_{s'}\zeta=1$ and $\partial_\varepsilon\zeta=-y$. The chord meets $\operatorname{int}K$, so for every $y$ except those of its two ends $\tilde f$ is continuous at $(y,s)$, and dominated convergence gives (1). By dominated convergence again, the right sides of (1) are continuous in $(\theta,s)$, so $V_f$ is $C^1$.

Apply this with $f=1$. Since $V_1(\theta,a)=t$ and $\partial_sV_1=-L<0$, the implicit function theorem shows that $a$ is $C^1$ in $(\theta,t)$, with
$$a_\theta=m\cdot v,\qquad a_t=-1/L. \tag{2}$$
As $m\cdot u=a$, this gives $m=au+a_\theta v$.

**First moments.** Let $G(\theta,t)=\int_{\{x\in K:\,x\cdot u\ge a\}}x\,dx$. By (1), applied to the coordinates of $x$, and (2),
$$G_t=m,\qquad G_\theta=\int_Sx\,\big((x-m)\cdot v\big)\,d\ell=\int_S(x-m)\big((x-m)\cdot v\big)\,d\ell=\tfrac{1}{12}L^3\,v .$$
Let $H=u\cdot G$. Then $H_\theta=v\cdot G+u\cdot G_\theta=v\cdot G$, hence
$$H_{\theta\theta}+H=\tfrac1{12}L(\theta,a(\theta,t))^3,\qquad H_t=a,\qquad H_{\theta t}=v\cdot m=a_\theta. \tag{3}$$

**Convexity.** Since $K=-K$ is convex, $L(\theta,\cdot)$ is even and concave, so it is non-increasing on $[0,h(\theta))$. As $a$ decreases in $t$, $L(\theta,a(\theta,t))$ is non-decreasing in $t$. For small $\varepsilon>0$ put $a_\varepsilon=\varepsilon^{-1}(H(\cdot,t+\varepsilon)-H(\cdot,t))$. By (3) $a_\varepsilon$ is $C^2$ in $\theta$ and $a_\varepsilon''+a_\varepsilon\ge0$. For $|\theta-\theta_0|\le\pi$,
$$a_\varepsilon(\theta)-a_\varepsilon(\theta_0)\cos(\theta-\theta_0)-a_\varepsilon'(\theta_0)\sin(\theta-\theta_0)=\int_{\theta_0}^\theta\sin(\theta-\varphi)\,(a_\varepsilon''+a_\varepsilon)(\varphi)\,d\varphi\ \ge0 .$$
Let $\varepsilon\to0$. By (3), $a_\varepsilon\to a$ and $a_\varepsilon'\to a_\theta$ pointwise, so $a(\theta,t)\ge m(\theta_0,t)\cdot u(\theta)$ for all $\theta,\theta_0$.

Hence $m(\theta_0,t)\in K_t$, and it lies on the line $x\cdot u(\theta_0)=a(\theta_0,t)$. So $a(\cdot,t)$ is the support function of $K_t$. If $z\in K_t$ lies on the same line, then $a(\theta,t)-z\cdot u(\theta)\ge0$ with equality at $\theta_0$. So $z\cdot v(\theta_0)=a_\theta(\theta_0,t)=m\cdot v(\theta_0)$, and $z=m$. Every support line of $K_t$ thus touches it at one point, so $K_t$ is strictly convex. $\square$

**From now on $K_t=\lambda K$ with $t$ fixed**, and $a(\theta)=a(\theta,t)$. By Lemma 2, $K$ is strictly convex and $a=\lambda h$. Since $0<a<h$, we get $0<\lambda<1$. Let $X(\theta)$ be the unique point of $K$ with $X\cdot u=h$. Lemma 2 now says:

$$\text{the chord of }K\text{ on the line }\{x\cdot u(\theta)=\lambda h(\theta)\}\text{ has midpoint }m(\theta)=\lambda X(\theta). \tag{4}$$

We also use the following consequence of strict convexity.

> (C) For a strictly convex $K$, the length of the chords of $K$ in a fixed direction is a strictly concave function on the interval of parallel lines meeting $K$. In particular it takes each value at most twice.

(A proper convex combination of two parallel chords on different lines lies in a chord of $K$, and its ends are interior points of $K$.)

## 3. Regularity

**Lemma 3.** *$\partial K$ is of class $C^1$.*

*Proof.* It suffices to prove this for $K_t=\lambda K$. Suppose $K_t$ has more than one support line at some $m_0\in\partial K_t$; note $m_0\ne0$. Then there is a non-degenerate interval $I$, of length less than $\pi$, such that for $\theta\in I$ the support line of $K_t$ with normal $u(\theta)$ passes through $m_0$. By Lemma 2, $m_0$ is the midpoint of the chord $[P_-(\theta),P_+(\theta)]$ of $K$ on that line. For different $\theta\in I$ these are different lines through $m_0$, so the points $P_+(\theta)$ are pairwise distinct.

By central symmetry $-P_-(\theta)\in\partial K$, and
$$-P_-(\theta)-P_+(\theta)=-2m_0 .$$
So the line $\ell_\theta$ through $P_+(\theta)$ parallel to $m_0$ contains two distinct boundary points of $K$ at distance $2|m_0|$. By strict convexity these are the only boundary points of $K$ on $\ell_\theta$, so the chord $K\cap\ell_\theta$ has length exactly $2|m_0|$. A given line is $\ell_\theta$ for at most two values of $\theta$. So infinitely many parallel chords of $K$ have the same length, which contradicts (C). $\square$

*Remark.* Werner and Ye [WY, Lemma 2] state this in all dimensions. We give a separate argument because we were unable to follow one step of the proof in the arXiv version (v1): the constant $c$ in inequality (4) there is said to depend only on $K$, but as we read it, it also depends on the chosen points $x_i$, and so on $\varepsilon$. We have not seen the journal version. An author-hosted later copy has the same step. Stancu [St3, Sec. 2.3] gives another proof of $C^1$ regularity in the centrally symmetric case.

Meyer and Reisner [MR, Theorem 3(c)] also showed that the flotation surface is of class $C^2$ when $K$ is smooth, strictly convex and centrally symmetric. Their Corollary 2 gives positivity of the quadratic form used in the curvature argument; compare [St3] and [WY]. So the curvature step in the next lemma is not claimed as new; we give a direct planar proof.

**Lemma 4.** *$\partial K$ is $C^\infty$ with positive curvature. As $\theta$ increases, both ends of the chord in (4) move counterclockwise along $\partial K$ with non-zero speed.*

*Proof.* Write the ends as $X_\pm(\theta)=m\pm r\,v$ with $r>0$. By (2), $a'=m\cdot v$.

*Positive curvature.* The chord passes through $m\in\operatorname{int}K$, so it is transversal to the $C^1$ curve $\partial K$. Thus the ends of the chord on $\{x\cdot u(\theta)=s\}$ are $C^1$ functions of $(\theta,s)$ near $s=a(\theta)$. Since $a\in C^1$, $X_\pm$ and $m$ are $C^1$ in $\theta$, so $a'=m\cdot v\in C^1$ and $a,h\in C^2$.

For fixed $\theta$ the derivatives of the ends in $s$ have the form $u-Av$ (for $X_+$) and $u+Bv$ (for $X_-$), so $\partial_sL=-(A+B)$. The function $L(\theta,\cdot)$ is even and, by (C), strictly concave. So its derivative at $s=a>0$ is negative, and $A+B>0$. Differentiating $X_\pm\cdot u=a$ gives
$$X_\pm'\cdot u=a'-X_\pm\cdot v=\mp r. \tag{5}$$
Now $X_\pm'$ and the $s$-derivative of the same end are both tangent to $\partial K$ at that end. Comparing $u$-components, $X_+'=-r(u-Av)$ and $X_-'=r(u+Bv)$. Hence $m'=\tfrac r2(A+B)\,v$. As $m=au+a'v$, also $m'=(a+a'')v$, so $a+a''=\tfrac r2(A+B)>0$. Therefore $h+h''>0$.

*Smoothness.* We first note, for $k\ge2$:

> if $h\in C^k$ and $h+h''>0$, then $\partial K$ is a $C^k$ curve.

Indeed $X=hu+h'v$ and $X'=(h+h'')v$. So arc length $\sigma$ satisfies $d\sigma/d\theta=h+h''\in C^{k-2}$, which is positive. Hence $\sigma(\theta)$ and its inverse $\theta(\sigma)$ are $C^{k-1}$. The unit tangent $dX/d\sigma=v(\theta(\sigma))$ is then $C^{k-1}$ in $\sigma$, and $X$ is $C^k$ in $\sigma$. The curvature is $1/(h+h'')>0$.

Now suppose $h\in C^k$, $k\ge2$. Then $\partial K$ is $C^k$. By transversality and the implicit function theorem the ends of the chord on $\{x\cdot u(\theta)=s\}$ are $C^k$ in $(\theta,s)$. So $X_\pm(\theta)$ are $C^k$, and so is $X=(X_++X_-)/(2\lambda)$. Then $h'=X\cdot v\in C^k$, that is, $h\in C^{k+1}$. Starting from $k=2$, induction gives $h\in C^\infty$ and $\partial K\in C^\infty$.

*Motion of the ends.* Let $T_\pm$ be the counterclockwise unit tangents of $\partial K$ at $X_\pm$. Going counterclockwise, $\partial K$ enters the cap $\{x\cdot u>a\}$ at $X_-$ and leaves it at $X_+$, transversally. So $T_-\cdot u>0>T_+\cdot u$. By (5), $X_\pm'$ is a positive multiple of $T_\pm$. $\square$

## 4. The identity for quadratic forms

Since $w(X,X')=h(h+h'')>0$, we may reparametrise $\partial K$ counterclockwise by a smooth parameter $s$ with
$$w(X,X_s)=1 .$$
(So $s$ is twice the area swept from $0$.) By central symmetry $X(s+P)=-X(s)$ with $P=|K|$. Differentiating, $w(X,X_{ss})=0$, so
$$X_{ss}=-k\,X,\qquad k=w(X_s,X_{ss})>0, \tag{6}$$
with $k$ smooth and $P$-periodic. Positivity holds because $\partial K$ has positive curvature.

For the $\theta$ belonging to $s$, write the ends of the chord (4) as $X_-=X(a(s))$ and $X_+=X(b(s))$. (The letter $a$ no longer denotes the support function of $K_t$.) The arc of $\partial K$ from $X_-$ to $X_+$ through $X(s)$ lies in $\{x\cdot u\ge\lambda h>0\}$, so it contains no pair of antipodal points. We can thus choose
$$a(s)<s<b(s)<a(s)+P,\qquad a(s+P)=a(s)+P,\quad b(s+P)=b(s)+P .$$
By Lemma 4, $a$ and $b$ are smooth and strictly increasing. Since $X_s$ is a positive multiple of $v$, $X_+-X_-=c(s)X_s(s)$ with $c>0$.

Let $q(x)=S(x,x)$ be a quadratic form, $S$ symmetric bilinear, and let $p(s)=q(X(s))$. Since $q(-x)=q(x)$, $p$ is $P$-periodic. From $q(m+z)-q(m-z)=4S(m,z)$ with $m=\lambda X$ and $z=\tfrac c2X_s$,
$$p(b(s))-p(a(s))=2\lambda c(s)\,S(X,X_s)=\lambda c(s)\,p'(s),\qquad \lambda c(s)>0. \tag{7}$$
Here and below, a prime on functions of $s$ is $d/ds$.

We call a $P$-periodic $C^1$ function *strictly unimodal* if the circle $\mathbb R/P\mathbb Z$ splits into two arcs, with the points of minimum and maximum as ends, such that the function is strictly increasing on one and strictly decreasing on the other.

**Lemma 5.** *Let $p=q(X)$ be strictly unimodal. Then $p'$ changes sign at each of its zeros. In particular, its only zeros are the points of minimum and maximum.*

*Proof.* Let $p'(s_0)=0$ and $a_0=a(s_0)$, $b_0=b(s_0)$. By (7), $p(a_0)=p(b_0)$, and $a_0\not\equiv b_0$ mod $P$. A strictly unimodal function takes its minimum and its maximum once, and each value in between exactly twice, once inside each arc. So $a_0,b_0$ are interior points of different arcs. As $s$ increases through $s_0$, $a(s)$ and $b(s)$ strictly increase. So one of $p(a(s)),p(b(s))$ strictly increases and the other strictly decreases near $s_0$. Their difference is strictly monotone and vanishes at $s_0$, so it changes sign there. By (7), so does $p'$. Inside each of the two arcs $p'$ does not change sign, which gives the last statement. $\square$

## 5. Forms with a double zero

**From now on suppose that $K$ is not an ellipse.** Let $V$ be the $3$-dimensional space of quadratic forms on $\mathbb R^2$.

(a) *If $0\ne q\in V$, then $q(X(s))$ is not constant.* If it were a constant $C_0\neq0$, then $\partial K$, a closed curve around $0$, would lie in the conic $\{q=C_0\}$. That conic would have to be an ellipse and equal to $\partial K$. If the constant were $0$, $q$ would vanish on every line through $0$, so $q=0$.

(b) *$k$ is not constant.* If $k$ were constant, (6) would give $X(s)=\cos(\sqrt k\,s)\,e+\sin(\sqrt k\,s)\,f$, an ellipse.

For each $s$ define
$$Q_s(x)=w(x,X_s(s))^2+k(s)\,w(X(s),x)^2 .$$
If $x=\alpha X(s)+\beta X_s(s)$, then $\alpha=w(x,X_s)$ and $\beta=w(X,x)$, so $Q_s(x)=\alpha^2+k(s)\beta^2$ is positive definite. Also $Q_{s+P}=Q_s$. Geometrically, $\{Q_s=1\}$ is the ellipse centred at $0$ that osculates $\partial K$ at $X(s)$.

**Lemma 6.** *Let $0\ne q=S(\cdot,\cdot)\in V$ and $p=q(X)$.*

1. *$p'(s)=p''(s)=0$ if and only if $q=\mu Q_s$ for some $\mu\ne0$.*
2. *If $q=\mu Q_s$, then $p'''(s)=-2\mu k'(s)$.*
3. *For fixed $x$, $\dfrac{d}{ds}Q_s(x)=k'(s)\,w(X(s),x)^2$.*

*Proof.* By (6),
$$p'=2S(X,X_s),\qquad p''=2S(X_s,X_s)-2kS(X,X),\qquad p'''=-8kS(X,X_s)-2k'S(X,X).$$
So $p'(s)=p''(s)=0$ means $S(X,X_s)=0$ and $S(X_s,X_s)=kS(X,X)$, that is, $q=\mu Q_s$ with $\mu=S(X,X)$. This proves 1, and 2 follows. For 3, with $\alpha=w(x,X_s(s))$ and $\beta=w(X(s),x)$ we have $\alpha'=k\beta$ and $\beta'=-\alpha$, so $(\alpha^2+k\beta^2)'=k'\beta^2$. $\square$

Let
$$C=\{s\in\mathbb R/P\mathbb Z:k'(s)=0\},\qquad N=\{\mu Q_s:s\in C,\ \mu\neq0\}.$$
By Lemma 6, **if $q\notin N\cup\{0\}$, every zero of $p'$ has order at most $2$**; in particular the zeros of $p'$ are isolated.

## 6. A segment avoiding $N$

**Lemma 7.** *There are $s_1$ with $k'(s_1)\neq0$ and a linear form $l\neq0$ such that, with $z=Q_{s_1}$,*
$$q_\tau=(1-\tau)z+\tau\,l^2\notin N\cup\{0\}\qquad\text{for all }\tau\in[0,1].$$

*Proof.* We use Sard's theorem only for smooth maps between $1$-dimensional manifolds: the image of the set where the derivative vanishes has measure zero.

*Choice of $s_1$.* Let $\gamma:\mathbb R/P\mathbb Z\to\mathbb P(V)$, $\gamma(s)=[Q_s]$. This is smooth. By Lemma 6(3), $\gamma'(s)=0$ if and only if $k'(s)=0$, because $w(X(s),\cdot)^2$ has rank one and so is not a multiple of $Q_s$. By (b) there is $s^*$ with $k'(s^*)\ne0$. So there are an open neighbourhood $W$ of $\gamma(s^*)$ in $\mathbb P(V)$ and a smooth $F:W\to\mathbb R$ with $(F\circ\gamma)'(s^*)\neq0$. Let $\Omega=\gamma^{-1}(W)$, an open set containing $s^*$, and let $g=F\circ\gamma:\Omega\to\mathbb R$. Since $g'=0$ on $C\cap\Omega$, the set $g(C\cap\Omega)$ has measure zero. On the other hand $g$ maps a small interval $I\subset\Omega$ around $s^*$, on which $k'\neq0$, onto a non-degenerate interval. Choose $s_1\in I$ with $g(s_1)\notin g(C\cap\Omega)$. Then $z=Q_{s_1}\notin N$: if $Q_{s_1}=\mu Q_{s}$ with $s\in C$, then $\gamma(s)=\gamma(s_1)\in W$, so $s\in C\cap\Omega$ and $g(s)=g(s_1)$, a contradiction.

*Choice of $l$.* Let $\pi:V\to V/\mathbb Rz$ be the quotient map onto a $2$-dimensional space, and let $\Omega_1=\{s:\pi(Q_s)\ne0\}$, an open set. Since $z\notin N$, no $Q_s$ with $s\in C$ is a multiple of $z$, so $C\subset\Omega_1$. The map $\psi:\Omega_1\to\mathbb P(V/\mathbb Rz)$, $\psi(s)=[\pi(Q_s)]$, is smooth, and by Lemma 6(3) its derivative vanishes on $C$. So $\psi(C)$ has measure zero in the projective line $\mathbb P(V/\mathbb Rz)$.

Take linear coordinates $(\xi,\eta)$ on $\mathbb R^2$ in which $z=\xi^2+\eta^2$, and for $\varphi\in\mathbb R$ let $l_\varphi=\xi\cos\varphi+\eta\sin\varphi$. Then
$$l_\varphi^2=\tfrac12z+\tfrac12\big((\xi^2-\eta^2)\cos2\varphi+2\xi\eta\sin2\varphi\big).$$
The classes of $\xi^2-\eta^2$ and $2\xi\eta$ form a basis of $V/\mathbb Rz$. So $\varphi\mapsto[\pi(l_\varphi^2)]$ is a local diffeomorphism onto the projective line, and for almost every $\varphi$ its value is not in $\psi(C)$. Fix such a $\varphi$ and let $l=l_\varphi$. The coordinates $(\xi,\eta)$ are not used again.

*Conclusion.* $q_\tau$ is positive definite for $\tau<1$, and $q_1=l^2\ne0$. For $\tau=0$, $q_0=z\notin N$. For $\tau>0$, $\pi(q_\tau)=\tau\pi(l^2)\neq0$ and $[\pi(q_\tau)]=[\pi(l^2)]\notin\psi(C)$, so $q_\tau\notin N$. $\square$

## 7. End of the proof

Take $s_1$, $l$ and $q_\tau$ from Lemma 7, put $p_\tau=q_\tau(X)$, and let
$$U=\{\tau\in[0,1]:p_\tau'\text{ has exactly two zeros mod }P,\text{ both simple}\}.$$

**$U$ is open in $[0,1]$.** Simple zeros persist under $C^1$-small perturbations of $p_\tau'$, and no zeros appear elsewhere on the compact circle.

**$1\in U$.** Here $p_1=l(X)^2$ and $p_1'=2\,l(X)\,l(X_s)$. The line $\ker l$ passes through $0\in\operatorname{int}K$ and meets $\partial K$ in one antipodal pair, so $l(X(s))=0$ for exactly one $s=s_a$ mod $P$. Next, $l(X_s(s))=0$ means that the tangent at $X(s)$ is parallel to $\ker l$. By strict convexity and smoothness this holds at exactly one antipodal pair, so for exactly one $s=s_b$ mod $P$. Since $X,X_s$ are linearly independent, $s_a\ne s_b$. Finally $p_1''(s_a)=2\,l(X_s(s_a))^2>0$ and $p_1''(s_b)=2\,l(X)\,l(X_{ss})=-2k(s_b)\,l(X(s_b))^2<0$. So both zeros are simple.

**$0\notin U$.** $p_0=Q_{s_1}(X)$ has $p_0'(s_1)=p_0''(s_1)=0$ by Lemma 6.

**Contradiction.** The set $[0,1]\setminus U$ is closed, contains $0$ and does not contain $1$. Let $T<1$ be its largest element. For $\tau\in(T,1]$ the two simple zeros of $p_\tau'$ divide the circle into an arc where $p_\tau'\ge0$ and an arc where $p_\tau'\le0$. Let $\tau\downarrow T$ along a sequence for which the ends of these arcs converge. We obtain two complementary closed arcs, possibly degenerate, with $p_T'\ge0$ on one and $p_T'\le0$ on the other. Neither arc is a single point: otherwise $p_T'$ would have one sign on the whole circle, so the periodic function $p_T$ would be constant, contrary to (a).

Since $q_T\notin N\cup\{0\}$, the zeros of $p_T'$ are isolated. So $p_T$ is strictly increasing on one arc and strictly decreasing on the other, that is, strictly unimodal. By Lemma 5, $p_T'$ has exactly two zeros and changes sign at both. By Section 5 each has order at most $2$. At a zero of order exactly $2$ there is no sign change, so both zeros are simple. Hence $T\in U$, a contradiction.

So $K$ is an ellipse, and Theorem 1 is proved. $\blacksquare$

## 8. Remarks

1. **Where symmetry is used.** Central symmetry gives (4), the $C^1$ argument of Lemma 3, the concavity argument for $A+B>0$, and the half-turn periodicity of $q(X)$. Over a full turn $l(X)^2$ has four turning points, so the starting point $1\in U$ of Section 7 is lost. This is consistent with the non-symmetric examples of [ANRSY].
2. **The case $t=|K|/2$.** For centrally symmetric $K$ centred at $0$, the cutting lines at half area all pass through $0$, so the intersection is $\{0\}$ and no positive homothety is possible. Equation (7) degenerates. A different question concerns the rescaled limit $K_t/(|K|/2-t)$ as $t$ approaches half area from below; see [Z, Section 3.3 and the remark after Theorem 4.17].
3. **Dimension.** The argument uses the order of points on a closed curve. We do not know a version for $n\ge3$, and nothing is claimed there.

## References

"Opened" means that the text, or the passages used, was read while preparing this draft. "Not opened" means that the reference is cited through another paper. "Checked at review" means that the passages named were read in a later source check of the draft, not when it was written.

- [ANRSY] M. A. Alfonseca, F. Nazarov, D. Ryabogin, A. Stancu, V. Yaskin, *Two results on the homothety conjecture for convex bodies of flotation on the plane*, Rev. Un. Mat. Argentina 69 (2026), 93–108. **Checked at review** (introduction, Theorems 1.1–1.2 and parts of Section 4).
- [BL] I. Bárány, D. G. Larman, *Convex bodies, economic cap coverings, random polytopes*, Mathematika 35 (1988), 274–291. **Not opened**; only the publisher's opening extract was seen at review.
- [FRSY] A. Fish, D. Ryabogin, W. R. Sun, V. Yaskin, *On determination of convex bodies by their section functions*, arXiv:2610.10229 (2026). **Opened** (introduction and part of Section 5).
- [MR] M. Meyer, S. Reisner, *A geometric property of the boundary of symmetric convex bodies and convexity of flotation surfaces*, Geom. Dedicata 37 (1991), 327–337. **Checked at review (26 December 2026):** the publicly indexed original article text, pp. 327–337, was read, including Theorem 1 and Corollary 2, Theorem 3 and its proof, Lemma 4 and Theorem 5. DOI: [10.1007/BF00181409](https://doi.org/10.1007/BF00181409). The OCR is imperfect; relevant prose statements and conclusions are clear. Section 2 separately proves what is needed in the plane.
- [St1] A. Stancu, *The floating body problem*, Bull. London Math. Soc. 38 (2006), 839–846. **Not opened** in full; the abstract was checked at review, and the theorem as quoted in [St2, Theorem 2.4].
- [St2] A. Stancu, *Two volume product inequalities and their applications*, Canad. Math. Bull. 52 (2009), 464–472. **Checked at review** (Sections 2–3).
- [St3] A. Stancu, *The homothety conjecture for centrally symmetric bodies of revolution*, arXiv:2612.31613v1 (2026). **Opened** (whole text).
- [SW1] C. Schütt, E. Werner, *The convex floating body*, Math. Scand. 66 (1990), 275–290. **Checked at review** (pp. 275–278 and 287–290).
- [SW2] C. Schütt, E. Werner, *Homothetic floating bodies*, Geom. Dedicata 49 (1994), 335–348. **Not opened**; described through [St3], [WY] and, at review, the zbMATH review.
- [WY] E. Werner, D. Ye, *On the homothety conjecture*, Indiana Univ. Math. J. 60 (2011), 1–20. **arXiv:0911.0642v1 opened** (introduction, the statement of Lemma 1, and Lemma 2 with its proof); an author-hosted later copy was **checked at review** (Lemma 2); **typeset journal version not opened.**
- [Z] B. Zawalski, *On the homothety conjecture for the body of flotation and the body of buoyancy on a plane*, arXiv:2507.11850 (2025). **Opened** (introduction and statements).
