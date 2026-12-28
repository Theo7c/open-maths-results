# Images of continuous bilinear maps of linearly compact spaces (Bergman, Question 21)

Source: G. M. Bergman, *Continuity of homomorphisms on pro-nilpotent algebras*, arXiv:1007.0223v3, Section 7, Question 21
(label `Q.ab`; Illinois J. Math. 55 (2011) 749-770). 

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The answer to Question 21 and Theorems A and B are [Lean-verified](lean/README.md); Theorem C and the remarks are not. Not peer reviewed. Novelty and priority are not established.

## 0. Conventions and results

As in the source, k is a field with **no topology** (equivalently, discrete); a linearly compact space is a Hausdorff
linearly topologized k-space in which every family of cosets of closed subspaces with the finite intersection property
has a common point. CITED (source, Section 2, lemma `L.lncp/fd` (iii)): these are exactly the spaces k^I with the product
topology, k discrete. For C = k^J call |J| the *weight* of C (well defined for infinite J; it is the dimension of the
continuous dual). Subscripts denote coordinates and e_i the unit vectors.

"Bicontinuous" (v3) reads "continuous" in the author's current file. Lemma 1 shows that separate and joint continuity
agree here, so the wording does not matter.

**Definition.** For an infinite cardinal kappa, k has **(C_kappa)** if every set of at most kappa polynomials over k
(in any variables), each finite subset of which has a common zero in k, has a common zero in k.

**Theorem A.** Let kappa be an infinite cardinal. Every continuous bilinear f: A x B -> C with A, B, C linearly compact
and C of weight <= kappa has closed image **iff** k has (C_kappa).

**Theorem B.**
1. A finite field has (C_kappa) for every kappa.
2. An infinite field k fails (C_kappa) for every kappa >= |k|.
3. An algebraically closed infinite field has (C_kappa) iff kappa < |k|.
4. The real numbers, and every henselian discretely valued field (Q_p, K((t)), ...), fail (C_omega).

**Corollary (Question 21).** The answer is **yes for every finite field and no for every infinite field.**
For k algebraically closed and infinite, the image is always closed when weight(C) < |k|, and there is a
counterexample of weight exactly |k|.

**Theorem C (topologically finitely generated algebras).** For a field k the following are equivalent:
1. k has (C_omega);
2. {ab : a, b in A} is closed for every inverse limit A of nilpotent (not necessarily associative) k-algebras which has a
   dense finitely generated subalgebra;
3. the same for *associative* A generated topologically by 6 elements.

So in the setting of Bergman's main theorem the product set is always closed if k is finite, or uncountable and
algebraically closed (e.g. the complex numbers), and can fail to be closed over every countably infinite field, over R,
over Q_p and over K((t)).

## 1. The explicit counterexample for Question 21 (PROVED)

Let k be infinite, A = k^2, B = C = k x k^k, and
f((x,z),(w,(y_t)_{t in k})) = ( zw, ((x - tz) y_t)_{t in k} ).
f is bilinear. Each output coordinate is a function of at most 3 input coordinates; since k is discrete it is locally
constant, so f is jointly (hence separately) continuous. All three spaces are linearly compact.

Let c be the all-ones vector.
- c is not in the image: zw = 1 gives z != 0; then for t = x/z the t-coordinate is 0, not 1.
- c is in the closure: a basic neighbourhood of c prescribes the first coordinate and those in a finite set F of t's.
  Pick x in k \ F (k is infinite), z = w = 1, y_t = 1/(x - t) for t in F and y_t = 0 otherwise.

So the image is not closed. If k is finite, then k^I is compact by Tychonoff, C is Hausdorff, and the image of a continuous
map is compact, hence closed (with Lemma 1 if f is only assumed separately continuous). This settles Question 21.

## 2. Lemma 1: structure of bilinear maps (PROVED)

**Lemma 1.** Let f: k^I x k^{I'} -> k^J be bilinear and separately continuous. Then each coordinate f_j has the form
sum over a finite set of (i,i') of alpha_{ii'} a_i b_{i'}. In particular f is jointly continuous.

*Proof.* We may take J a point. For fixed a, f(a,.) is a continuous linear functional on k^{I'}, so it involves finitely
many coordinates: f(a,b) = sum_{i'} phi_{i'}(a) b_{i'}, where phi(a) = (phi_{i'}(a)) has finite support and
phi_{i'}(a) = f(a,e_{i'}) is continuous in a. So phi: k^I -> k^{I'} is continuous linear, and its image W is linearly
compact (source, `L.lcp<=` (iii)) and consists of finitely supported vectors.

*W is finite-dimensional.* Suppose not. Choose recursively w_n in W and i_n in I' with w_n(i_m) = 0 for m < n and
w_n(i_n) != 0: the vectors of W vanishing at i_1,...,i_{n-1} form a subspace of finite codimension in W, so a nonzero one
exists, and i_n is any point of its support. The i_n are distinct. By triangularity, for each n some w in
span(w_1,...,w_n) has w(i_1) = ... = w(i_n) = 1. So the cosets {w in W : w(i_n) = 1} of closed subspaces of W have the
finite intersection property, and by linear compactness some w in W equals 1 at every i_n. It has infinite support, a
contradiction.

Hence only finitely many phi_{i'} are nonzero. Each is a continuous linear functional on k^I, so it involves finitely many
coordinates. QED

## 3. Proof of Theorem A (PROVED)

**(C_kappa) implies closed images.** Let C = k^J with |J| <= kappa and let c be in the closure of the image. By Lemma 1 the
equations f_j(a,b) = c_j (j in J) are at most kappa polynomial equations in the coordinates of a and b. Every finite
subset is solvable because c is in the closure. By (C_kappa) all are solvable together (unused coordinates are set to 0),
so c is in the image.

**Reduction to quadratic systems.** Suppose Sigma witnesses the failure of (C_kappa): at most kappa polynomials, in at most
kappa variables X, finitely solvable but not solvable. Introduce a variable t_m for each monomial m of positive degree in X.
Take the equations t_{mx} = t_m t_x (m a monomial, x in X) and, for each p in Sigma, the linear equation obtained by
replacing each monomial m in p by t_m. This is a system Q of at most kappa equations of degree <= 2 in at most kappa
variables t_i (i in I). A common zero x of a finite part of Sigma gives a solution t_m = m(x) of all the equations
t_{mx} = t_m t_x and the corresponding linear ones, so Q is finitely solvable. A solution of Q satisfies
t_m = m((t_x)) by induction on degree, hence gives a solution of Sigma. So Q is not solvable.

**Closed images imply (C_kappa).** Given Q as above, write its members as
q(t) = sum alpha_{ij} t_i t_j + sum beta_i t_i + gamma (finite sums). Let A = B = k^{{0} u I} and let f(a,b) have coordinates
- a_0 b_0;
- a_i b_0 - a_0 b_i, for i in I;
- q^(a,b) = sum alpha_{ij} a_i b_j + sum beta_i a_i b_0 + gamma a_0 b_0, for q in Q.

This is continuous, bilinear, and has target weight <= kappa. Let c have coordinates 1, 0, 0.
- c is in the closure: for a finite part of Q with solution t, take a_0 = b_0 = 1 and a_i = b_i = t_i.
- c is not in the image: if f(a,b) = c, put t_i = a_i b_0 = a_0 b_i. As a_0 b_0 = 1, we get
  t_i t_j = (a_i b_0)(a_0 b_j) = a_i b_j, so q(t) = q^(a,b) = 0 for all q in Q, a contradiction. QED

## 4. Proof of Theorem B (PROVED)

1. For k finite, k^X is compact and the zero set of each polynomial is closed.

2. The |k| equations (x - t) y_t = 1, t in k, are finitely solvable since k is infinite, but not solvable (take t = x).

3. Failure for kappa >= |k| is part 2. Let k be algebraically closed, kappa < |k| infinite, and Sigma a finitely solvable
set of at most kappa polynomials, in a set X of at most kappa variables. The ideal generated by Sigma in R = k[X] is proper:
an identity 1 = sum r_i p_i involves finitely many p_i, which have a common zero. Let m be a maximal ideal containing it
and L = R/m. Then dim_k L <= dim_k R <= kappa < |k|. If some theta in L were transcendental over k, the |k| elements
1/(theta - t) (t in k) would be linearly independent over k (partial fractions), which is impossible. So L is algebraic
over k, L = k, and the images of the variables are a common zero of Sigma.

4. *Reals.* The equations x - n = s_n^2 (n = 1, 2, ...) are finitely solvable, but a solution would have x >= n for all n.
*Henselian discretely valued k*, with valuation ring O, uniformizer pi and valuation v. For y in k:
y is in O iff z^2 + z = pi y^2 has a solution z in k. If y is in O, then modulo pi the polynomial Z^2 + Z - pi y^2 has the
simple root 0, so Hensel's lemma applies. If v(y) < 0, then v(pi y^2) = 1 + 2v(y) is odd and negative, while v(z^2 + z)
is >= 0 if v(z) >= 0 and equals 2v(z), an even number, if v(z) < 0. Now consider
x x' = 1, x = pi^n y_n, z_n^2 + z_n = pi y_n^2 (n = 1, 2, ...).
For n <= N take x = pi^N. A solution of all of them would have v(x) >= n for all n, so x = 0, contradicting x x' = 1. QED

**Remark (CITED/standard).** A field that is kappa^+-saturated has (C_kappa) by definition; for instance a nonprincipal
ultraproduct of countably many fields over a countable index set is aleph_1-saturated (Chang-Keisler, Theorem 6.1.1). So
(C_omega) is not limited to finite and algebraically closed fields. R and the complex numbers have the same cardinality
but behave differently, so |k| alone does not decide (C_omega).
A ring satisfying (C_kappa) for all kappa is what the literature calls equationally compact; that such fields are finite is
known (Haley proves it for semisimple noetherian rings, Pacific J. Math. 62 (1976); seen only through a search summary).

## 5. Transfer to algebras (PROVED)

For a continuous bilinear f: A x B -> C as above, give P = A + B + C (direct sum, product topology) the product
(a,b,c)(a',b',c') = (0,0,f(a,b')). All triple products are 0, so P is associative and nilpotent. By Lemma 1, finitely many
coordinates of f depend on finitely many coordinates of a and b. So the open subspaces "these coordinates of c, and a
finite set of coordinates of a and b containing the ones they need, vanish" are ideals, form a base at 0, and have
finite-dimensional quotients. Hence P is an inverse limit of finite-dimensional nilpotent associative algebras. Its
product set is {0} x {0} x f(A x B). So over every infinite k there is a pro-nilpotent associative algebra whose product
set is not closed. This answers Bergman's motivating question about {ab : a, b in A}. This P has no dense finitely
generated subalgebra when it is infinite-dimensional: a finitely generated subalgebra S has S.S.S = 0, so it is
finite-dimensional, hence closed.

## 6. Proof of Theorem C (PROVED)

**(1) => (2).** Let A be an inverse limit of nilpotent algebras with a dense subalgebra S generated by g_1,...,g_r.
Replacing the algebras in the system by the images of A, onto which S maps, we may take them finite-dimensional (source,
Remark after Theorem `T.main`). So A is linearly compact with continuous multiplication. Let S_(n) be the span of
all products, with any bracketing, of at least n of the generators g_i (repetitions allowed), and let J_n be its closure.
As S = C_n + S_(n) with C_n finite-dimensional (spanned by the monomials of length < n), the closed subspace C_n + J_n
contains S, so it is A. Thus J_n is closed of finite codimension, hence open. The kernels N of the maps from A to the
algebras of the system form a base at 0. Each A/N is nilpotent, so N contains some S_(n), and hence J_n. So the J_n form a
countable base at 0. If A = k^J, then each J_n contains all vectors vanishing on some finite set F_n of coordinates. Since
the intersection of the J_n is 0, J is the union of the F_n, so it is countable. Now Theorem A applies to the
multiplication A x A -> A.

**(2) => (3)** is trivial.

**(3) => (1).** Suppose (C_omega) fails. By Section 3 there is a countable system Q of polynomials of degree <= 2 in variables
t_1, t_2, ... which is finitely solvable but not solvable.

*The big algebra.* Let D = k<<u,s>> be the algebra of all formal series in words in u, s, including the empty word. Let E be
the space of all formal infinite linear combinations of the nonempty words
 w, p w, p' w, w r, w v, p w r, p w v, p' w r, p' w v (w a word in u, s),
with concatenation as product, any product that is not on this list being 0. Equivalently, E is the completion of the
free algebra without 1 on p, p', u, s, r, v modulo all words in which p or p' is not first or r or v is not last. So E is
associative. Each word has finitely many factorizations, so the product is defined. Words of length >= n span closed ideals
with finite-dimensional nilpotent quotients, and E is the inverse limit of these quotients.

Let M be the closed subspace pDr + pDv + p'Dr + p'Dv. Then EM = ME = 0, so *every closed subspace of M is a closed ideal of
E*. If a has components p alpha + p' alpha' and b has components rho r + omega v (alpha, alpha', rho, omega in D),
the M-component of ab is
 p(alpha rho)r + p(alpha omega)v + p'(alpha' rho)r + p'(alpha' omega)v. (*)
No other components of a and b contribute: a word pwr factors only as (p w_1)(w_2 r), and similarly for the others.

*The quotient.* For x in D let x[w] be its coefficient at the word w. Define countably many continuous functionals on D:
- l_i(x) = x[u^i] - x[s^i], for i >= 1;
- g_q(x) = sum alpha_{ij} x[u^i s^j] + sum beta_i x[u^i] + gamma x[1], for q = sum alpha_{ij} t_i t_j + sum beta_i t_i + gamma in Q.

Let X be the common kernel of all l_i and g_q, let U be the closed span of the u^i (i >= 1), and V the closed span of the
s^j (j >= 1). Put K = pXr + pUv + p'Vr, a closed subspace of M and so a closed ideal, and let A = E/K. Then A is associative
and topologically generated by the images of p, p', u, s, r, v. By linear compactness it is the inverse limit of the
finite-dimensional nilpotent algebras E/(K + E_n), E_n being the closed span of the words of length >= n.
Let c be the image in A of pv + p'r + p'v.

*c is not a product.* Suppose it is. Lifting the factors to E and using (*) gives alpha, alpha', rho, omega in D with
 alpha' omega = 1, pi := alpha omega in 1 + U, sigma := alpha' rho in 1 + V, alpha rho in X.
A one-sided inverse in the power series ring D is two-sided (alpha' and omega have nonzero constant terms, so they are
units), so omega alpha' = 1 and
 alpha rho = alpha (omega alpha') rho = pi sigma.
Write pi = sum pi_i u^i and sigma = sum sigma_j s^j with pi_0 = sigma_0 = 1. Then (pi sigma)[u^i s^j] = pi_i sigma_j. From
l_i(pi sigma) = 0 we get pi_i = sigma_i =: t_i for i >= 1, and then g_q(pi sigma) = q(t) = 0 for every q in Q. So Q is
solvable, a contradiction.

*c is in the closure of the product set.* The map D/X -> k^omega given by all l_i and g_q is continuous and injective, so by
linear compactness it is a homeomorphism onto its image (source, `L.lncp/fd` (iv)). So a base at 0 of D/X is given by the
vanishing of finitely many of the functionals. The blocks pDr, pDv, p'Dr, p'Dv of M are independent, so pDr ∩ K = pXr and
pDr + K is closed; hence the image of pDr in A is a closed copy of D/X. So every neighbourhood of c in A contains
c + (image of p x r) for all x in D at which finitely many suitable functionals vanish. Given finitely many of them, let t be a solution of the finitely many q
involved, with t_i := 0 for the variables that do not occur, and put t_0 = 1. Let
 a = p(sum t_i u^i) + p', b = (sum t_j s^j) r + v.
With pi = sum t_i u^i and sigma = sum t_j s^j, ab = p pi sigma r + p pi v + p' sigma r + p'v. Modulo K this is
c + (image of p pi sigma r), because pi - 1 is in U and sigma - 1 is in V. Every l_i vanishes on pi sigma, and so do the
finitely many chosen g_q. So ab is in the prescribed neighbourhood of c. Hence c is in the closure, and the product set of
A is not closed. QED

**Example.** For k countable, k = {tau_1, tau_2, ...}, the system (x - tau_n) y_n = 1 can be used directly; it already has
degree 2.

**Remark.** By Bergman's Theorem 11, A_(2) is open, hence closed, for the algebra A just built. So closedness of the span of the
products does not force closedness of the set of products, even in the associative topologically finitely generated case.

## 7. What is not claimed

- Theorem C (3) is about associative algebras. Whether topologically finitely generated pro-nilpotent **Lie** or **Jordan**
  algebras over fields failing (C_omega) can have a non-closed product set is not treated (GAP, separate question). The
  positive direction (1) => (2) covers them.
- 6 generators are not claimed to be minimal.
- No classification of the fields with (C_omega) is given beyond Theorem B.
