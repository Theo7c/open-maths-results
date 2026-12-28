# No perfect locally compact T1 semigroup topology on Omega^Omega

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The Theorem and the finite-rank Corollary are [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.

Answers **no**, for every infinite Omega, the closing Question of Mesyan-Mitchell-Peresse, arXiv:1809.04590v2.

**Conventions (theirs).** Maps act on the right: (k)fg = ((k)f)g. Omega^Omega is *semitopological* if all left and right translations are continuous; every topological semigroup is semitopological. *Locally compact*: every point has an open neighbourhood contained in a compact set. *Perfect*: no isolated points. c_γ is the constant map with value γ. Note h c_γ = c_γ and c_γ h = c_{(γ)h}.

**Theorem.** Let Omega be infinite and let T be a T1 topology making Omega^Omega a semitopological semigroup. If some constant map has an open neighbourhood contained in a compact set, then that constant map is isolated. Hence no locally compact T1 (in particular Hausdorff) topology on Omega^Omega that makes it a semitopological semigroup, let alone a topological semigroup, is perfect.

Only separate continuity, T1, and local compactness at one constant map are used. The case of |Omega| of uncountable cofinality is Theorem loc-comp-perf of the paper; the case of countable cofinality (including Omega countable) is what the Question left open.

## Two lemmas from the paper (reproved for completeness)

**Lemma 1** (their Theorem point-finer, (2)=>(3)). T contains the pointwise topology P. So T is Hausdorff.

*Proof.* Given α, β choose γ ≠ α and let g send β to γ and everything else to α. For h in Omega^Omega, c_α h g = c_α iff ((α)h)g = α iff (α)h ≠ β. As {c_α} is T-closed and h -> c_α h g is continuous, {h : (α)h ≠ β} is closed. Complements of these sets are a subbase of P. P is Hausdorff. ∎

**Lemma 2** (their Proposition iso-prop(1)). Let U be an open neighbourhood of c_γ, let β be in Omega, and suppose D = {α : no f in U has (α)f = β} has |D| = |Omega|. Then c_γ is isolated.

*Proof.* If β = γ then D is empty, as c_γ is in U; so β ≠ γ. Let (γ)g = γ and (α)g = β for α ≠ γ. Put U' = {y : yg in U}; it is open and contains c_γ. If y is in U' and α is in D, then (α)yg ≠ β, so (α)y = γ. Let Γ = Omega \ D. If Γ is empty, U' = {c_γ}. Otherwise |D| = |Omega| >= |Γ|, so some h has (D)h = Γ. The set U'' = {y : hy in U'} is open and contains c_γ. If y is in U'', then (α)hy = γ for α in D, so y = γ on Γ. Hence U' ∩ U'' = {c_γ} is open. ∎

## Proof of the Theorem

Relabel so that the constant map is c_0. Suppose c_0 is not isolated, and let W be open, K compact, c_0 in W ⊆ K. Write Σ_α = {(α)f : f in K}.

**(a) Each Σ_α is finite.** K is P-compact by Lemma 1, and f -> (α)f is P-continuous into the discrete set Omega. (Their Proposition compact-prop.)

**(b)** By Lemma 2, for every open V containing c_0 and every β, the set of α with β not in {(α)f : f in V} has fewer than |Omega| elements.

**Case 1: Omega uncountable.** Let N_β = {α : β not in Σ_α}. By (b) with V = W ⊆ K, |N_β| < |Omega| for all β. We find a countably infinite B ⊆ Omega with |∪_{β in B} N_β| < |Omega|.
- If cf(|Omega|) is uncountable, any countably infinite B works.
- If cf(|Omega|) is countable, write |Omega| = sup_n κ_n with infinite cardinals κ_n < |Omega|. Each β has |N_β| <= κ_n for some n. Omega is infinite and is a union of countably many sets {β : |N_β| <= κ_n}; as Omega is uncountable, one of these sets is infinite. Take B a countably infinite subset of it. The union has at most ℵ_0·κ_n = κ_n < |Omega| elements.

Pick α outside this union. Then B ⊆ Σ_α, contradicting (a).

**Case 2: Omega countable.** Take Omega = {0,1,2,...}.

*Choice of g_k.* For k >= 1 let V_k = W ∩ {f : (i)f = 0 for all i <= k}. By Lemma 1 it is open, and it contains c_0. By (b) with V = V_k and β = k, all but finitely many α have k in {(α)f : f in V_k}. So choose x_k in Omega and g_k in V_k with (x_k)g_k = k.

*g_k -> c_0 in T.* Let V be T-open with c_0 in V. K\V is a closed subset of the compact space K, so it is T-compact, hence P-compact, hence P-closed (P is Hausdorff). As c_0 is not in K\V, there is m such that every f in K with (i)f = 0 for all i <= m lies in V. So g_k is in V for all k >= m.

*The contradiction.* By (a) choose w_k in Omega \ Σ_k for each k >= 1. Define maps a, b by

(0)a = 0, (k)a = w_k; (0)b = 0, (k)b = x_k (k >= 1).

(No distinctness of the x_k or w_k is needed.) The map f -> b f a is T-continuous, being a composite of a left and a right translation, and b c_0 a = c_{(0)a} = c_0. So b g_k a -> c_0, and b g_k a is in W ⊆ K for all large k. But

(k) b g_k a = ((x_k)g_k)a = (k)a = w_k, which is not in Σ_k,

so b g_k a is not in K for any k >= 1. Contradiction. ∎

## Corollary (uses one more result of the paper)

In a locally compact T1 semitopological semigroup topology on Omega^Omega, Omega infinite, every map of finite rank is isolated. *Proof.* Constant maps are isolated by the Theorem. The last Proposition of their isolated-points material, part (1), says: if f is isolated and |(Omega)f| <= |(Omega)g| < ℵ_0, then g is isolated. ∎ (CITED for that step, not reproved here.)

## Checks that the hypotheses matter

- P itself is perfect, Hausdorff and a semigroup topology, but no point has a compact neighbourhood: consistent.
- The discrete topology is locally compact and Hausdorff, but not perfect: consistent.
- The indiscrete topology is compact, perfect and a semigroup topology, but not T1: T1 cannot be dropped.
- `check_identities.py` exhausts |Omega| = 4 for the algebra in Lemma 2 and in Case 2. It does not test the topology or the infinite cardinal steps.
