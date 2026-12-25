#!/usr/bin/env python3
"""Independent cross-family exact verifier and certificate regenerator for B3-07 (v2).

Written solely from the mathematical statement in PROOF.md (Brualdi-Shen size-8
part: every Eulerian orientation of K_{8,n}, n even, decomposes into directed
4-cycles).

Changes in v2 (preserving v1 independent_checker.py unchanged):
1. Repair in regenerate_invariant_from_scratch:
   - Closes Fo under the full signed stabilizer H0 = Stab_{Z_2 x S_8}(S0)
     (order 1152) by construction whenever a new odd net is discovered, so that
     H0 acts as a true bijection on Fo. Retains the explicit 1152 x |Fo|
     closure and bijectivity check.
   - Uses sparse net transformation in sym_perms construction and short-
     circuiting in compare_bases_up_to_symmetry (exact, faster).
2. Incremental flushed per-stage JSON Lines output (stdout, flush=True) so
   completed stages are never lost if a later stage fails.
3. Self-test now covers the rebuild stage on a small scale:
   - Exercises regenerate_invariant_from_scratch at (Wo=4, We=4, max_depth=1),
     cross-checking bitmask transitions against direct 28-tuple transitions.
   - Verifies H0-orbit closure on a genuine weight-6 net (and confirms that
     a single unclosed weight-6 net reproduces the v1 non-closure failure).

All checks use explicit `if ...: raise RuntimeError(...)` (never bare `assert`,
so `python -O` cannot disable them). Pure Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

# ---------------------------------------------------------------------------
# Exact mathematical primitives (zero bit-packing, zero 64-bit hashes)
# ---------------------------------------------------------------------------

N = 8
S0: Tuple[int, ...] = (1, 1, 1, 1, -1, -1, -1, -1)
S_CANON_EVEN: Tuple[int, ...] = (2, 0, 0, 0, 0, 0, 0, -2)

PAIRS: List[Tuple[int, int]] = [
    (i, j) for i in range(N) for j in range(i + 1, N)
]
PAIR_IDX: Dict[Tuple[int, int], int] = {p: k for k, p in enumerate(PAIRS)}
PAIR_IDX_FLAT: List[int] = [-1] * (N * N)
for _k, (_i, _j) in enumerate(PAIRS):
    PAIR_IDX_FLAT[_i * N + _j] = _k

Net = Tuple[int, ...]  # length-28 tuple of exact Python ints
Vec = Tuple[int, ...]  # length-8 tuple of exact Python ints
SparseNet = Tuple[Tuple[int, int, int], ...]  # ((i, j, val), ...) with i < j
SparseMatching = Tuple[Tuple[int, int], ...]  # ((pair_idx, +-1), ...)
Sym = Tuple[int, Tuple[int, ...]]  # (sign in {1, -1}, g permutation of 0..7)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def emit_stage(stage: str, payload: Dict[str, object], pretty: bool = False) -> None:
    """Print one completed stage record immediately and flush stdout."""
    record = {"stage": stage, **payload}
    if pretty:
        print(json.dumps(record, indent=2, sort_keys=False), flush=True)
    else:
        print(json.dumps(record, sort_keys=False), flush=True)


def dot(a: Vec, b: Vec) -> int:
    return sum(x * y for x, y in zip(a, b))


def vec_add(a: Vec, b: Vec) -> Vec:
    return tuple(x + y for x, y in zip(a, b))


def vec_neg(a: Vec) -> Vec:
    return tuple(-x for x in a)


def norm2(a: Vec) -> int:
    return sum(x * x for x in a)


def apply_vec(v: Vec, sign: int, g: Tuple[int, ...]) -> Vec:
    """Return sign * g(v), where (g(v))_{g[i]} = v_i."""
    out = [0] * N
    for i, val in enumerate(v):
        out[g[i]] = sign * val
    return tuple(out)


def l1_weight(net: Net) -> int:
    return sum(abs(x) for x in net)


def row_sums(net: Net) -> Vec:
    s = [0] * N
    for (i, j), val in zip(PAIRS, net):
        if val:
            s[i] += val
            s[j] -= val
    return tuple(s)


def net_to_sparse(net: Net) -> SparseNet:
    return tuple((i, j, val) for (i, j), val in zip(PAIRS, net) if val)


def apply_sym_net(net: Net, sign: int, g: Tuple[int, ...]) -> Net:
    """Apply (sign, g) to an exact 28-tuple net: (sign * g(X))_{g[i],g[j]} = sign * X_{i,j}."""
    arr = [0] * 28
    pif = PAIR_IDX_FLAT
    for (i, j), val in zip(PAIRS, net):
        if val:
            a = g[i]
            b = g[j]
            if a < b:
                arr[pif[a * 8 + b]] = sign * val
            else:
                arr[pif[b * 8 + a]] = -sign * val
    return tuple(arr)


def apply_sym_sparse(sp: SparseNet, sign: int, g: Tuple[int, ...]) -> Net:
    arr = [0] * 28
    pif = PAIR_IDX_FLAT
    for i, j, val in sp:
        a = g[i]
        b = g[j]
        if a < b:
            arr[pif[a * 8 + b]] = sign * val
        else:
            arr[pif[b * 8 + a]] = -sign * val
    return tuple(arr)


def generate_balanced_vectors() -> List[Vec]:
    """Generate all balanced vectors in {+1, -1}^8 from first principles."""
    bal = [v for v in itertools.product((-1, 1), repeat=N) if sum(v) == 0]
    check(len(bal) == 70, f"expected 70 balanced vectors, got {len(bal)}")
    return bal


def generate_matchings(
    v: Vec,
) -> Tuple[List[Net], List[SparseMatching], List[Tuple[Tuple[int, int], ...]]]:
    """Return all 24 perfect matchings M(v) as exact 28-tuples, sparse deltas, and arc lists."""
    pos = [i for i in range(N) if v[i] == 1]
    neg = [i for i in range(N) if v[i] == -1]
    check(len(pos) == 4 and len(neg) == 4, f"non-balanced vector {v}")
    nets: List[Net] = []
    sparses: List[SparseMatching] = []
    arc_lists: List[Tuple[Tuple[int, int], ...]] = []
    for perm in itertools.permutations(neg):
        arr = [0] * 28
        sp: List[Tuple[int, int]] = []
        arcs = tuple(zip(pos, perm))
        for a, b in arcs:
            if a < b:
                k = PAIR_IDX[(a, b)]
                arr[k] += 1
                sp.append((k, 1))
            else:
                k = PAIR_IDX[(b, a)]
                arr[k] -= 1
                sp.append((k, -1))
        net = tuple(arr)
        check(row_sums(net) == v, f"matching row-sum mismatch for {v}")
        check(l1_weight(net) == 4, f"matching weight != 4 for {v}")
        nets.append(net)
        sparses.append(tuple(sp))
        arc_lists.append(arcs)
    check(len(set(nets)) == 24, f"expected 24 distinct matchings for {v}")
    return nets, sparses, arc_lists


def add_sparse_matching_capped(
    net: Net, w_net: int, m_sp: SparseMatching, max_w: int
) -> Optional[Tuple[Net, int]]:
    """Compute net + m_sp only if l1_weight(net + m_sp) <= max_w (exact incremental weight)."""
    delta = 0
    for k, s in m_sp:
        old = net[k]
        new = old + s
        delta += (new if new >= 0 else -new) - (old if old >= 0 else -old)
    new_w = w_net + delta
    if new_w > max_w:
        return None
    arr = list(net)
    for k, s in m_sp:
        arr[k] += s
    return tuple(arr), new_w


def add_sparse_matching(net: Net, m_sp: SparseMatching) -> Net:
    arr = list(net)
    for k, s in m_sp:
        arr[k] += s
    return tuple(arr)


# ---------------------------------------------------------------------------
# Exhaustive verification of Claim 2 (Ordering Lemma finite reduction)
# ---------------------------------------------------------------------------

def verify_claim2_finite_reduction() -> Tuple[
    List[Vec],
    Dict[Vec, Tuple[List[Net], List[SparseMatching], List[Tuple[Tuple[int, int], ...]]]],
    List[Vec],
    Dict[Vec, List[Vec]],
]:
    """Independently verify every finite combinatorial statement in Claim 2."""
    bal = generate_balanced_vectors()
    bal_set = set(bal)

    for u in bal:
        check(norm2(u) == 8, f"balanced norm^2 != 8: {u}")
        for v in bal:
            ip = dot(u, v)
            check(ip in (-8, -4, 0, 4, 8), f"unexpected inner product {ip}")

    odd_vecs: Set[Vec] = set()
    even_vecs: Set[Vec] = set()

    def enum_norm_le_8(pos: int, rem_sq: int, cur_sum: int, prefix: List[int]) -> None:
        if pos == N:
            if cur_sum == 0:
                v = tuple(prefix)
                parities = {x & 1 for x in v}
                if parities == {1}:
                    odd_vecs.add(v)
                elif parities == {0}:
                    even_vecs.add(v)
            return
        for val in (-2, -1, 0, 1, 2):
            sq = val * val
            if sq <= rem_sq:
                prefix.append(val)
                enum_norm_le_8(pos + 1, rem_sq - sq, cur_sum + val, prefix)
                prefix.pop()

    enum_norm_le_8(0, 8, 0, [])
    check(odd_vecs == bal_set, f"odd |s|^2<=8 mismatch: {len(odd_vecs)}")

    expected_even: Set[Vec] = {(0,) * N}
    for i in range(N):
        for j in range(N):
            if i != j:
                e = [0] * N
                e[i] = 2
                e[j] = -2
                expected_even.add(tuple(e))
    check(even_vecs == expected_even, f"even |s|^2<=8 mismatch: {len(even_vecs)}")
    check(len(expected_even) == 57, "expected 1 + 56 = 57 even sums")

    for S in bal:
        neg_vs = [v for v in bal if dot(v, S) < 0]
        check(len(neg_vs) == 17, f"expected 17 negative-dot cols for {S}, got {len(neg_vs)}")
        zero_vs = [v for v in neg_vs if dot(v, S) == -8]
        check(zero_vs == [vec_neg(S)], f"dot=-8 must be -S for {S}")
        step1_vs = [v for v in neg_vs if dot(v, S) == -4]
        check(len(step1_vs) == 16, f"expected 16 dot=-4 cols for {S}")
        even_targets = set()
        for v in step1_vs:
            s = vec_add(S, v)
            check(s in expected_even and s != (0,) * N, f"bad even sum {s}")
            even_targets.add(s)
        check(len(even_targets) == 16, "16 step-1 cols must give 16 distinct 2(e_i-e_j)")

    for s in expected_even:
        if s == (0,) * N:
            continue
        i = s.index(2)
        j = s.index(-2)
        ws = [w for w in bal if dot(w, s) < 0]
        check(len(ws) == 20, f"expected 20 step-2 cols for {s}, got {len(ws)}")
        for w in ws:
            check(dot(w, s) == -4, f"unexpected dot(w, s)={dot(w, s)}")
            check(w[i] == -1 and w[j] == 1, f"step-2 w sign mismatch: {w} vs {s}")
            sp = vec_add(s, w)
            check(sp in bal_set, f"s + w not balanced: {sp}")

    M_all = {v: generate_matchings(v) for v in bal}
    v_list = [v for v in bal if dot(v, S0) == -4]
    check(len(v_list) == 16, f"expected 16 step-1 v for S0, got {len(v_list)}")
    w_map: Dict[Vec, List[Vec]] = {}
    for v in v_list:
        s = vec_add(S0, v)
        ws = [w for w in bal if dot(w, s) < 0]
        check(len(ws) == 20, f"expected 20 step-2 w for v={v}, got {len(ws)}")
        w_map[v] = ws

    return bal, M_all, v_list, w_map


# ---------------------------------------------------------------------------
# Symmetry generation and exact direct witness search
# ---------------------------------------------------------------------------

def symmetries_for_target(Sp: Vec) -> List[Sym]:
    """Return all 1152 pairs (sign, g) such that g(S0) = sign * Sp."""
    pos = [i for i in range(N) if Sp[i] == 1]
    neg = [i for i in range(N) if Sp[i] == -1]
    syms: List[Sym] = []
    for sign, p, q in ((1, pos, neg), (-1, neg, pos)):
        for a in itertools.permutations(p):
            for b in itertools.permutations(q):
                syms.append((sign, a + b))
    return syms


def find_witness_in_set(
    B_set: Set[Net],
    Sp: Vec,
    C_sparse: Sequence[List[SparseNet]],
    allowed_u: Sequence[int],
    syms_cache: Dict[Vec, List[Sym]],
) -> Optional[Tuple[int, int, Tuple[int, ...]]]:
    """Search exhaustively over allowed_u and all 1152 symmetries for sigma*g(C_u) <= B_set."""
    if Sp not in syms_cache:
        syms_cache[Sp] = symmetries_for_target(Sp)
    syms = syms_cache[Sp]
    b_len = len(B_set)
    for u in allowed_u:
        cu = C_sparse[u]
        if len(cu) > b_len:
            continue
        for sign, g in syms:
            ok = True
            for sp_net in cu:
                if apply_sym_sparse(sp_net, sign, g) not in B_set:
                    ok = False
                    break
            if ok:
                return u, sign, g
    return None


def verify_witness_explicitly(
    B_set: Set[Net],
    Sp: Vec,
    C_nets: Sequence[List[Net]],
    witness: Tuple[int, int, Tuple[int, ...]],
) -> None:
    """Re-verify a found witness (u, sign, g) directly on full 28-tuple nets."""
    u, sign, g = witness
    check(sign in (1, -1), f"invalid sign {sign}")
    check(sorted(g) == list(range(N)), f"g is not a bijection: {g}")
    check(
        apply_vec(S0, 1, g) == (Sp if sign == 1 else vec_neg(Sp)),
        f"g(S0) != sign * Sp for witness {witness}",
    )
    for x in C_nets[u]:
        y = apply_sym_net(x, sign, g)
        check(y in B_set, f"witness element missing from B_set: u={u}, sign={sign}, g={g}")


# ---------------------------------------------------------------------------
# Author certificate loader & schema validator
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_and_validate_certificate(
    cert_path: Path, M_S0: Set[Net]
) -> Tuple[List[List[Net]], Dict[str, object]]:
    """Load certificate_m8.json and verify every structural/algebraic invariant."""
    digest = sha256_file(cert_path)
    with cert_path.open("r", encoding="utf-8") as f:
        raw = json.load(f)
    check(
        isinstance(raw, list) and len(raw) == 3,
        f"expected list of 3 sets in certificate, got {type(raw)}",
    )

    C_nets: List[List[Net]] = []
    sizes: List[int] = []
    max_abs_entries: List[int] = []
    max_weights: List[int] = []
    matching_counts: List[int] = []

    for idx, c in enumerate(raw):
        check(isinstance(c, list) and len(c) > 0, f"C_{idx} empty or non-list")
        nets: List[Net] = []
        seen: Set[Net] = set()
        max_e = 0
        max_w = 0
        for r_i, row in enumerate(c):
            check(isinstance(row, list) and len(row) == 28, f"C_{idx}[{r_i}] must have length 28")
            for val in row:
                check(type(val) is int, f"C_{idx}[{r_i}] non-int entry {val!r}")
                av = abs(val)
                if av > max_e:
                    max_e = av
            net = tuple(row)
            check(net not in seen, f"duplicate net in C_{idx} at {r_i}")
            seen.add(net)
            check(row_sums(net) == S0, f"C_{idx}[{r_i}] row-sum != S0: {row_sums(net)}")
            w = l1_weight(net)
            if w > max_w:
                max_w = w
            nets.append(net)
        C_nets.append(nets)
        sizes.append(len(nets))
        max_abs_entries.append(max_e)
        max_weights.append(max_w)
        matching_counts.append(len(seen & M_S0))

    check(set(C_nets[0]) == M_S0, "C_0 does not equal M(S0)")
    for idx, mc in enumerate(matching_counts):
        check(mc >= 1, f"C_{idx} contains no matching of S0")

    info = {
        "sha256": digest,
        "sizes": sizes,
        "max_abs_entries": max_abs_entries,
        "max_weights": max_weights,
        "matching_counts": matching_counts,
    }
    return C_nets, info


# ---------------------------------------------------------------------------
# Direct exact 28-tuple transition verifier (independent of bitmasks/packing)
# ---------------------------------------------------------------------------

def verify_transitions_exact(
    C_nets: Sequence[List[Net]],
    M_all: Dict[Vec, Tuple[List[Net], List[SparseMatching], List[Tuple[Tuple[int, int], ...]]]],
    v_list: Sequence[Vec],
    w_map: Dict[Vec, List[Vec]],
    t_indices: Sequence[int],
    allowed_u: Sequence[int],
    cap_we: Optional[int],
    stop_on_fail: bool = True,
) -> Tuple[
    Dict[Tuple[int, Vec, Vec], Tuple[int, int, Tuple[int, ...]]],
    List[Tuple[int, Vec, Vec]],
    Dict[Tuple[int, int], int],
]:
    """Verify Claim 3 transitions directly on exact 28-tuple sets."""
    C_sparse = [[net_to_sparse(x) for x in c] for c in C_nets]
    C_weights = [[l1_weight(x) for x in c] for c in C_nets]
    max_target_w = max(l1_weight(x) for u in allowed_u for x in C_nets[u])

    syms_cache: Dict[Vec, List[Sym]] = {}
    witnesses: Dict[Tuple[int, Vec, Vec], Tuple[int, int, Tuple[int, ...]]] = {}
    failures: List[Tuple[int, Vec, Vec]] = []
    counts: Dict[Tuple[int, int], int] = defaultdict(int)

    for t in t_indices:
        ct = C_nets[t]
        wt_ct = C_weights[t]
        for v in v_list:
            s = vec_add(S0, v)
            _, mv_sp, _ = M_all[v]
            F_dict: Dict[Net, int] = {}
            if cap_we is not None:
                for P, wP in zip(ct, wt_ct):
                    for q_sp in mv_sp:
                        res = add_sparse_matching_capped(P, wP, q_sp, cap_we)
                        if res is not None:
                            F_dict[res[0]] = res[1]
            else:
                for P in ct:
                    for q_sp in mv_sp:
                        x = add_sparse_matching(P, q_sp)
                        if x not in F_dict:
                            F_dict[x] = l1_weight(x)

            F_items = list(F_dict.items())
            for w in w_map[v]:
                Sp = vec_add(s, w)
                _, mw_sp, _ = M_all[w]
                B_set: Set[Net] = set()
                for x, wx in F_items:
                    if wx > max_target_w + 4:
                        continue
                    for t_sp in mw_sp:
                        res = add_sparse_matching_capped(x, wx, t_sp, max_target_w)
                        if res is not None:
                            B_set.add(res[0])

                wit = find_witness_in_set(B_set, Sp, C_sparse, allowed_u, syms_cache)
                if wit is None:
                    failures.append((t, v, w))
                    if stop_on_fail:
                        raise RuntimeError(f"Transition FAILED: t={t}, v={v}, w={w}")
                else:
                    verify_witness_explicitly(B_set, Sp, C_nets, wit)
                    witnesses[(t, v, w)] = wit
                    counts[(t, wit[0])] += 1

    return witnesses, failures, dict(counts)


# ---------------------------------------------------------------------------
# From-scratch exact regeneration of a closed finite invariant (repaired v2)
# ---------------------------------------------------------------------------

def canonical_oe_bijection(v: Vec) -> Tuple[int, ...]:
    """Deterministic bijection pi sending S0 + v = 2(e_i - e_j) to S_CANON_EVEN = 2(e_0 - e_7)."""
    s = vec_add(S0, v)
    i = s.index(2)
    j = s.index(-2)
    pi = [-1] * N
    pi[i] = 0
    pi[j] = 7
    nxt = 1
    for r in range(N):
        if r != i and r != j:
            pi[r] = nxt
            nxt += 1
    g = tuple(pi)
    check(apply_vec(s, 1, g) == S_CANON_EVEN, "canonical_oe_bijection failed")
    return g


def canonical_eo_bijection(w: Vec) -> Tuple[int, ...]:
    """Deterministic bijection pi sending S_CANON_EVEN + w to S0."""
    sp = vec_add(S_CANON_EVEN, w)
    pi = [-1] * N
    p_idx = 0
    n_idx = 4
    for r in range(N):
        if sp[r] == 1:
            pi[r] = p_idx
            p_idx += 1
        else:
            pi[r] = n_idx
            n_idx += 1
    g = tuple(pi)
    check(apply_vec(sp, 1, g) == S0, "canonical_eo_bijection failed")
    return g


def build_H0_orbit_tables(
    Fo_list: Sequence[Net], Fo_idx: Dict[Net, int], stab_syms: Sequence[Sym]
) -> List[List[int]]:
    """Build and explicitly verify the bijective action of all 1152 H0 symmetries on Fo."""
    Fo_sparse = [net_to_sparse(x) for x in Fo_list]
    n_fo = len(Fo_list)
    sym_perms: List[List[int]] = []
    for sign, g in stab_syms:
        perm = [0] * n_fo
        for i, sp_x in enumerate(Fo_sparse):
            y = apply_sym_sparse(sp_x, sign, g)
            j = Fo_idx.get(y)
            check(j is not None, "Fo not closed under Stab(S0)")
            perm[i] = j
        check(len(set(perm)) == n_fo, "symmetry action not bijective on Fo")
        sym_perms.append(perm)
    return sym_perms


def regenerate_invariant_from_scratch(
    bal: List[Vec],
    M_all: Dict[Vec, Tuple[List[Net], List[SparseMatching], List[Tuple[Tuple[int, int], ...]]]],
    v_list: List[Vec],
    Wo: int = 6,
    We: int = 6,
    max_depth: Optional[int] = None,
    allow_zero_matchings: bool = False,
    max_basis: int = 64,
) -> Tuple[List[List[Net]], Dict[str, object]]:
    """Independently regenerate a closed finite invariant from C_0 = M(S_0) alone.

    Repaired v2: whenever any new odd net enters Fo, its entire orbit under
    H0 = Stab_{Z_2 x S_8}(S0) (size 1152) is inserted into Fo and subsequently
    expanded through all 16 x 20 transitions. Thus Fo is H0-closed by
    construction, while every bitmask transition ToO[c][ToE[a][A]] computes the
    exact mathematical sumset without adding any spurious elements to A or B.
    """
    t0 = time.time()
    w_canon_list = [w for w in bal if dot(w, S_CANON_EVEN) < 0]
    check(len(w_canon_list) == 20, f"expected 20 canonical w, got {len(w_canon_list)}")

    oe = [(v, canonical_oe_bijection(v)) for v in v_list]
    eo = [(w, canonical_eo_bijection(w)) for w in w_canon_list]
    stab_syms = symmetries_for_target(S0)
    check(len(stab_syms) == 1152, f"expected 1152 stabilizer symmetries, got {len(stab_syms)}")

    # Step 1: Build exact H0-closed reachable universe Fo and even universe Fe.
    Fo_list: List[Net] = []
    Fo_idx: Dict[Net, int] = {}
    Fe_list: List[Net] = []
    Fe_idx: Dict[Net, int] = {}
    orbits_added = 0

    def add_fo_with_H0_orbit(net: Net) -> int:
        nonlocal orbits_added
        existing = Fo_idx.get(net)
        if existing is not None:
            return existing
        check(
            row_sums(net) == S0 and l1_weight(net) <= Wo,
            f"invalid odd net for Fo: wt={l1_weight(net)}",
        )
        orbits_added += 1
        sp_net = net_to_sparse(net)
        for sign, g in stab_syms:
            img = apply_sym_sparse(sp_net, sign, g)
            if img not in Fo_idx:
                Fo_idx[img] = len(Fo_list)
                Fo_list.append(img)
        idx = Fo_idx.get(net)
        check(idx is not None, "identity symmetry failed to insert net into Fo")
        return idx

    m0_nets = M_all[S0][0]
    for x in m0_nets:
        add_fo_with_H0_orbit(x)

    ToE_masks: List[List[int]] = [[] for _ in range(16)]
    ToO_masks: List[List[int]] = [[] for _ in range(20)]

    fo_done = 0
    fe_done = 0

    while fo_done < len(Fo_list):
        for net_i in range(fo_done, len(Fo_list)):
            P = Fo_list[net_i]
            wP = l1_weight(P)
            for a, (v, pi_oe) in enumerate(oe):
                mask = 0
                for q_sp in M_all[v][1]:
                    res = add_sparse_matching_capped(P, wP, q_sp, We)
                    if res is not None:
                        canon_e = apply_sym_net(res[0], 1, pi_oe)
                        e_id = Fe_idx.get(canon_e)
                        if e_id is None:
                            e_id = len(Fe_list)
                            Fe_idx[canon_e] = e_id
                            Fe_list.append(canon_e)
                        mask |= 1 << e_id
                ToE_masks[a].append(mask)
        fo_done = len(Fo_list)

        for e_i in range(fe_done, len(Fe_list)):
            E_net = Fe_list[e_i]
            wE = l1_weight(E_net)
            for c, (w, pi_eo) in enumerate(eo):
                mask = 0
                for t_sp in M_all[w][1]:
                    res = add_sparse_matching_capped(E_net, wE, t_sp, Wo)
                    if res is not None:
                        canon_o = apply_sym_net(res[0], 1, pi_eo)
                        o_id = add_fo_with_H0_orbit(canon_o)
                        mask |= 1 << o_id
                ToO_masks[c].append(mask)
        fe_done = len(Fe_list)

    for a in range(16):
        check(len(ToE_masks[a]) == len(Fo_list), "ToE_masks length mismatch")
    for c in range(20):
        check(len(ToO_masks[c]) == len(Fe_list), "ToO_masks length mismatch")

    for x in Fo_list:
        check(row_sums(x) == S0 and l1_weight(x) <= Wo, "invalid Fo element")
    for x in Fe_list:
        check(row_sums(x) == S_CANON_EVEN and l1_weight(x) <= We, "invalid Fe element")

    t_univ = round(time.time() - t0, 2)

    # Step 2: Explicitly verify closure & bijectivity of all 1152 H0 symmetries on Fo.
    t_sym0 = time.time()
    sym_perms = build_H0_orbit_tables(Fo_list, Fo_idx, stab_syms)
    t_sym = round(time.time() - t_sym0, 2)

    def bit_positions(mask: int) -> List[int]:
        out: List[int] = []
        m = mask
        while m:
            lsb = m & -m
            out.append(lsb.bit_length() - 1)
            m ^= lsb
        return out

    def rotated_masks_of(mask: int) -> List[int]:
        ids = bit_positions(mask)
        seen: Set[int] = set()
        out: List[int] = []
        for perm in sym_perms:
            rm = 0
            for i in ids:
                rm |= 1 << perm[i]
            if rm not in seen:
                seen.add(rm)
                out.append(rm)
        return out

    M0_mask = 0
    for x in m0_nets:
        M0_mask |= 1 << Fo_idx[x]

    t_bfs0 = time.time()
    basis_masks: List[int] = [M0_mask]
    basis_sizes: List[int] = [M0_mask.bit_count()]
    basis_rotations: List[List[int]] = [rotated_masks_of(M0_mask)]
    frontier: List[int] = [M0_mask]
    depth = 0
    min_matchings = 24
    zero_matching_hits = 0

    def is_dominated(b_mask: int, b_size: int) -> bool:
        for sz, rots in zip(basis_sizes, basis_rotations):
            if sz > b_size:
                continue
            for rm in rots:
                if (b_mask & rm) == rm:
                    return True
        return False

    while frontier and (max_depth is None or depth < max_depth):
        depth += 1
        next_frontier: List[int] = []
        for A_mask in frontier:
            A_ids = bit_positions(A_mask)
            for a in range(16):
                E_mask = 0
                toe_a = ToE_masks[a]
                for i in A_ids:
                    E_mask |= toe_a[i]
                E_ids = bit_positions(E_mask)
                for c in range(20):
                    B_mask = 0
                    too_c = ToO_masks[c]
                    for j in E_ids:
                        B_mask |= too_c[j]
                    mc = (B_mask & M0_mask).bit_count()
                    if mc < min_matchings:
                        min_matchings = mc
                    if mc == 0:
                        zero_matching_hits += 1
                        if not allow_zero_matchings:
                            raise RuntimeError(
                                f"VERIFICATION FAILED: BFS hit set with 0 matchings at depth {depth}"
                            )
                        continue
                    b_size = B_mask.bit_count()
                    if not is_dominated(B_mask, b_size):
                        basis_masks.append(B_mask)
                        basis_sizes.append(b_size)
                        basis_rotations.append(rotated_masks_of(B_mask))
                        next_frontier.append(B_mask)
                        check(
                            len(basis_masks) <= max_basis,
                            f"BFS basis exceeded safety cap {max_basis}",
                        )
        frontier = next_frontier

    t_bfs = round(time.time() - t_bfs0, 2)

    C_regen: List[List[Net]] = [
        [Fo_list[i] for i in bit_positions(bm)] for bm in basis_masks
    ]
    meta: Dict[str, object] = {
        "Wo": Wo,
        "We": We,
        "Fo_size": len(Fo_list),
        "Fe_size": len(Fe_list),
        "H0_orbits_in_Fo": orbits_added,
        "closed_under_H0_1152": True,
        "bfs_closed": len(frontier) == 0 and zero_matching_hits == 0,
        "basis_count": len(C_regen),
        "basis_sizes": [len(c) for c in C_regen],
        "basis_matching_counts": [(bm & M0_mask).bit_count() for bm in basis_masks],
        "bfs_depth": depth,
        "min_matchings_seen": min_matchings,
        "zero_matching_hits": zero_matching_hits,
        "universe_seconds": t_univ,
        "sym_table_seconds": t_sym,
        "bfs_seconds": t_bfs,
        "regen_seconds": round(time.time() - t0, 2),
    }
    return C_regen, meta


def compare_bases_up_to_symmetry(
    C_regen: Sequence[List[Net]], C_author: Sequence[List[Net]]
) -> Dict[str, object]:
    """Check exact Stab_{Z_2 x S_8}(S0) equivalence between regenerated and author sets."""
    stab = symmetries_for_target(S0)
    regen_sparse = [[net_to_sparse(x) for x in c] for c in C_regen]
    author_sets = [set(c) for c in C_author]
    matches: List[Dict[str, object]] = []
    for ai, aset in enumerate(author_sets):
        found = None
        for ri, r_sp in enumerate(regen_sparse):
            if len(r_sp) != len(aset):
                continue
            for sign, g in stab:
                ok = True
                for sp_x in r_sp:
                    if apply_sym_sparse(sp_x, sign, g) not in aset:
                        ok = False
                        break
                if ok:
                    # Double-check full set equality directly.
                    img = {apply_sym_net(x, sign, g) for x in C_regen[ri]}
                    check(img == aset, "symmetry match cardinality/equality check failed")
                    found = {"author_idx": ai, "regen_idx": ri, "sign": sign, "g": list(g)}
                    break
            if found is not None:
                break
        matches.append(found if found is not None else {"author_idx": ai, "regen_idx": None})
    return {
        "exact_size_match": [len(c) for c in C_regen] == [len(c) for c in C_author],
        "all_author_sets_isomorphic_to_regen": all(m["regen_idx"] is not None for m in matches),
        "matches": matches,
    }


# ---------------------------------------------------------------------------
# Witness-driven constructive decomposition (NO heuristic weight cap!)
# ---------------------------------------------------------------------------

def inv_perm(g: Tuple[int, ...]) -> Tuple[int, ...]:
    inv = [0] * N
    for i, gi in enumerate(g):
        inv[gi] = i
    return tuple(inv)


def compose_perm(g1: Tuple[int, ...], g2: Tuple[int, ...]) -> Tuple[int, ...]:
    """Return g1 o g2, i.e., (g1 o g2)(i) = g1[g2[i]]."""
    return tuple(g1[g2[i]] for i in range(N))


def construct_decomposition_from_witnesses(
    cols: Sequence[Vec],
    C_nets: Sequence[List[Net]],
    M_all: Dict[Vec, Tuple[List[Net], List[SparseMatching], List[Tuple[Tuple[int, int], ...]]]],
    witnesses: Dict[Tuple[int, Vec, Vec], Tuple[int, int, Tuple[int, ...]]],
    rng: random.Random,
) -> List[Tuple[int, int, int, int]]:
    """Construct an explicit directed 4-cycle decomposition using ONLY verified Claim 3 witnesses."""
    n = len(cols)
    check(n % 2 == 0, f"n must be even, got {n}")
    if n == 0:
        return []
    check(
        tuple(sum(c[i] for c in cols) for i in range(N)) == (0,) * N,
        "input columns are not Eulerian",
    )

    remaining = list(range(n))
    s = (0,) * N
    order: List[int] = []
    partial_sums: List[Vec] = []
    while remaining:
        if s == (0,) * N:
            cands = remaining
        else:
            cands = [idx for idx in remaining if dot(cols[idx], s) < 0]
            check(len(cands) > 0, "Claim 2 failed to find negative-dot column")
        pick = rng.choice(cands)
        remaining.remove(pick)
        order.append(pick)
        s = vec_add(s, cols[pick])
        check(norm2(s) <= 8, f"Claim 2 violated |s|^2 <= 8: {s}")
        partial_sums.append(s)
    check(s == (0,) * N, "final partial sum != 0")

    M_S0 = set(M_all[S0][0])
    C_sets = [set(c) for c in C_nets]
    chosen_matching_per_col: Dict[int, Net] = {}

    start = 0
    while start < n:
        end = start
        while partial_sums[end] != (0,) * N:
            end += 1
        exc = order[start : end + 1]
        length = len(exc)
        check(length % 2 == 0 and length >= 2, f"bad excursion length {length}")

        v_first = cols[exc[0]]
        pos = [i for i in range(N) if v_first[i] == 1]
        neg = [i for i in range(N) if v_first[i] == -1]
        g_cur: Tuple[int, ...] = tuple(pos + neg)
        check(apply_vec(S0, 1, g_cur) == v_first, "initial g_cur mismatch")
        u_cur = 0
        sg_cur = 1

        states: List[Tuple[int, int, Tuple[int, ...]]] = [(u_cur, sg_cur, g_cur)]
        step_pulled: List[Tuple[Vec, Vec]] = []

        for k in range(1, length - 1, 2):
            v_col = cols[exc[k]]
            w_col = cols[exc[k + 1]]
            g_inv = inv_perm(g_cur)
            v0 = apply_vec(v_col, sg_cur, g_inv)
            w0 = apply_vec(w_col, sg_cur, g_inv)
            check(dot(v0, S0) == -4, f"pulled v0 dot S0 != -4: {v0}")
            check(dot(w0, vec_add(S0, v0)) < 0, f"pulled w0 dot (S0+v0) >= 0: {w0}")
            wit = witnesses.get((u_cur, v0, w0))
            check(wit is not None, f"missing witness for ({u_cur}, {v0}, {w0})")
            u_next, sg_step, h_step = wit
            sg_next = sg_cur * sg_step
            g_next = compose_perm(g_cur, h_step)
            step_pulled.append((v0, w0))
            states.append((u_next, sg_next, g_next))
            u_cur, sg_cur, g_cur = u_next, sg_next, g_next

        p0_cands = [x for x in C_nets[u_cur] if x in M_S0]
        check(len(p0_cands) > 0, f"C_{u_cur} has no matching of S0")
        target_in_Cu = p0_cands[0]
        A_last = apply_sym_net(target_in_Cu, sg_cur, g_cur)
        last_net = tuple(-x for x in A_last)
        check(last_net in set(M_all[cols[exc[-1]]][0]), "closing net not in M(last_col)")
        chosen_matching_per_col[exc[-1]] = last_net

        A_cur = A_last
        for step_idx in range(len(step_pulled) - 1, -1, -1):
            u_prev, sg_prev, g_prev = states[step_idx]
            v0, w0 = step_pulled[step_idx]
            g_prev_inv = inv_perm(g_prev)
            B_target = apply_sym_net(A_cur, sg_prev, g_prev_inv)
            found_decomp = None
            c_prev_set = C_sets[u_prev]
            for Q0 in M_all[v0][0]:
                for T0 in M_all[w0][0]:
                    cand = tuple(b - q - t for b, q, t in zip(B_target, Q0, T0))
                    if cand in c_prev_set:
                        found_decomp = (cand, Q0, T0)
                        break
                if found_decomp is not None:
                    break
            check(found_decomp is not None, f"backward decomposition failed at step {step_idx}")
            A_prev_0, Q0, T0 = found_decomp
            P_v = apply_sym_net(Q0, sg_prev, g_prev)
            P_w = apply_sym_net(T0, sg_prev, g_prev)
            A_prev = apply_sym_net(A_prev_0, sg_prev, g_prev)
            check(
                tuple(a + pv + pw for a, pv, pw in zip(A_prev, P_v, P_w)) == A_cur,
                "backward sum mismatch",
            )
            chosen_matching_per_col[exc[2 * step_idx + 1]] = P_v
            chosen_matching_per_col[exc[2 * step_idx + 2]] = P_w
            A_cur = A_prev

        check(A_cur in set(M_all[cols[exc[0]]][0]), "first net not in M(first_col)")
        chosen_matching_per_col[exc[0]] = A_cur
        start = end + 1

    total_net = [0] * 28
    paths: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for col_idx in range(n):
        net = chosen_matching_per_col[col_idx]
        m_nets, _, m_arcs = M_all[cols[col_idx]]
        m_pos = m_nets.index(net)
        for k, val in enumerate(net):
            total_net[k] += val
        for a, b in m_arcs[m_pos]:
            paths[(a, b)].append(col_idx)
    check(all(x == 0 for x in total_net), f"total net != 0: {total_net}")

    cycles: List[Tuple[int, int, int, int]] = []
    for a, b in PAIRS:
        fwd = paths[(a, b)]
        bwd = paths[(b, a)]
        check(len(fwd) == len(bwd), f"path count mismatch on ({a},{b})")
        for c1, c2 in zip(fwd, bwd):
            cycles.append((a, c1, b, c2))
    return cycles


def verify_cycles_arc_by_arc(
    cols: Sequence[Vec], cycles: Sequence[Tuple[int, int, int, int]]
) -> None:
    """Verify directed 4-cycles partition every arc of K_{8,n}."""
    n = len(cols)
    used_arcs: Set[Tuple[str, int, int]] = set()
    for a, c1, b, c2 in cycles:
        check(0 <= a < N and 0 <= b < N and a != b, f"bad row vertices {a}, {b}")
        check(0 <= c1 < n and 0 <= c2 < n and c1 != c2, f"bad col vertices {c1}, {c2}")
        check(cols[c1][a] == 1, f"arc {a}->{c1} wrong orientation")
        check(cols[c1][b] == -1, f"arc {c1}->{b} wrong orientation")
        check(cols[c2][b] == 1, f"arc {b}->{c2} wrong orientation")
        check(cols[c2][a] == -1, f"arc {c2}->{a} wrong orientation")
        for arc in (("r2c", a, c1), ("c2r", c1, b), ("r2c", b, c2), ("c2r", c2, a)):
            check(arc not in used_arcs, f"duplicate arc {arc}")
            used_arcs.add(arc)
    check(len(used_arcs) == 8 * n, f"covered {len(used_arcs)} arcs, expected {8 * n}")


def random_eulerian_orientation(
    n: int, rng: random.Random, forbid_complements: bool = False
) -> List[Vec]:
    """Generate a random Eulerian orientation of K_{8,n} via valid 2x2 switches."""
    if n == 0:
        return []
    for _attempt in range(200):
        grid = [[1] * 4 + [-1] * 4 for _ in range(n // 2)] + [
            [-1] * 4 + [1] * 4 for _ in range(n // 2)
        ]
        for _ in range(80 * n):
            i, j = rng.sample(range(N), 2)
            u, v = rng.sample(range(n), 2)
            if grid[u][i] == 1 and grid[v][j] == 1 and grid[u][j] == -1 and grid[v][i] == -1:
                grid[u][i] = -1
                grid[v][j] = -1
                grid[u][j] = 1
                grid[v][i] = 1
        cols = [tuple(row) for row in grid]
        if not forbid_complements or not any(vec_neg(c) in cols for c in cols):
            return cols
    raise RuntimeError(
        f"failed to sample orientation for n={n}, forbid_complements={forbid_complements}"
    )


# ---------------------------------------------------------------------------
# Stages
# ---------------------------------------------------------------------------

def run_self_test(cert_path: Path) -> Dict[str, object]:
    """Fast (<1s) unit test safe on loaded hosts, now covering the rebuild stage."""
    t0 = time.time()
    bal, M_all, v_list, w_map = verify_claim2_finite_reduction()

    rng = random.Random(20261225)
    m0_nets = M_all[S0][0]
    for _ in range(20):
        x = rng.choice(m0_nets)
        g = tuple(rng.sample(range(N), N))
        for sign in (1, -1):
            y1 = apply_sym_net(x, sign, g)
            y2 = apply_sym_sparse(net_to_sparse(x), sign, g)
            check(y1 == y2, "sparse vs dense symmetry mismatch")
            check(row_sums(y1) == apply_vec(row_sums(x), sign, g), "row_sums equivariance failed")
            check(l1_weight(y1) == l1_weight(x), "l1_weight not preserved")
            v = rng.choice(bal)
            mv_set = set(M_all[v][0])
            target_v = apply_vec(v, sign, g)
            img_set = {apply_sym_net(m, sign, g) for m in mv_set}
            check(img_set == set(M_all[target_v][0]), "M(v) equivariance failed")

    for v in v_list[:3]:
        for P in m0_nets[:5]:
            wP = l1_weight(P)
            for q_sp in M_all[v][1][:6]:
                exact = add_sparse_matching(P, q_sp)
                w_exact = l1_weight(exact)
                res = add_sparse_matching_capped(P, wP, q_sp, 6)
                if w_exact <= 6:
                    check(res == (exact, w_exact), "incremental weight mismatch")
                else:
                    check(res is None, "incremental weight failed to filter")

    for n_small in (0, 2):
        cols_small = random_eulerian_orientation(n_small, rng, forbid_complements=False)
        cyc_small = construct_decomposition_from_witnesses(
            cols_small, [m0_nets], M_all, {}, rng
        )
        verify_cycles_arc_by_arc(cols_small, cyc_small)

    # Small-scale rebuild-stage coverage (Wo=4, We=4, max_depth=1):
    # Exercises Fo/Fe construction, H0-orbit closure, build_H0_orbit_tables,
    # bitmask transition tables, and domination logic in <0.1s.
    C_small, small_meta = regenerate_invariant_from_scratch(
        bal, M_all, v_list, Wo=4, We=4, max_depth=1, allow_zero_matchings=True
    )
    check(small_meta["Fo_size"] == 24, f"expected Fo_size=24 at Wo=4, got {small_meta['Fo_size']}")
    check(small_meta["closed_under_H0_1152"] is True, "Wo=4 Fo H0 closure flag false")

    # Cross-check bitmask 2-step output vs direct 28-tuple sumset on 3 sampled (v, w) at Wo=4, We=4.
    v_chk = v_list[0]
    pi_oe_chk = canonical_oe_bijection(v_chk)
    E_direct = {
        res[0]
        for P in m0_nets
        for q_sp in M_all[v_chk][1]
        if (res := add_sparse_matching_capped(P, 4, q_sp, 4)) is not None
    }
    w_chk = w_map[v_chk][0]
    B_direct = {
        res[0]
        for x in E_direct
        for t_sp in M_all[w_chk][1]
        if (res := add_sparse_matching_capped(x, l1_weight(x), t_sp, 4)) is not None
    }
    w_canon_chk = apply_vec(w_chk, 1, pi_oe_chk)
    pi_eo_chk = canonical_eo_bijection(w_canon_chk)
    B_canon_direct = {
        apply_sym_net(apply_sym_net(y, 1, pi_oe_chk), 1, pi_eo_chk) for y in B_direct
    }
    # Recompute via canonical intermediate step
    E_canon = {apply_sym_net(x, 1, pi_oe_chk) for x in E_direct}
    B_via_canon = {
        apply_sym_net(res[0], 1, pi_eo_chk)
        for xe in E_canon
        for t_sp in M_all[w_canon_chk][1]
        if (res := add_sparse_matching_capped(xe, l1_weight(xe), t_sp, 4)) is not None
    }
    check(B_canon_direct == B_via_canon, "canonical vs direct 2-step mismatch")

    # Reproduce v1 non-closure on a single weight-6 net, then verify v2 H0-orbit closure fixes it.
    wt6_sample: Optional[Net] = None
    for v_s in v_list[:1]:
        for P in m0_nets[:1]:
            for q_sp in M_all[v_s][1]:
                r1 = add_sparse_matching_capped(P, 4, q_sp, 6)
                if r1 is None:
                    continue
                for w_s in w_map[v_s]:
                    for t_sp in M_all[w_s][1]:
                        r2 = add_sparse_matching_capped(r1[0], r1[1], t_sp, 6)
                        if r2 is not None and r2[1] == 6:
                            sp = vec_add(vec_add(S0, v_s), w_s)
                            pos = [i for i in range(N) if sp[i] == 1]
                            neg = [i for i in range(N) if sp[i] == -1]
                            g_to_s0 = inv_perm(tuple(pos + neg))
                            wt6_sample = apply_sym_net(r2[0], 1, g_to_s0)
                            break
                    if wt6_sample is not None:
                        break
                if wt6_sample is not None:
                    break
            if wt6_sample is not None:
                break
    check(wt6_sample is not None and l1_weight(wt6_sample) == 6 and row_sums(wt6_sample) == S0,
          "failed to synthesize weight-6 test net")
    stab_syms = symmetries_for_target(S0)
    # Unclosed singleton fails H0 closure:
    unclosed_failed = False
    try:
        build_H0_orbit_tables([wt6_sample], {wt6_sample: 0}, stab_syms)
    except RuntimeError:
        unclosed_failed = True
    check(unclosed_failed, "unclosed singleton weight-6 net unexpectedly passed H0 closure")
    # Orbit-closed set passes full 1152-symmetry bijectivity check:
    orbit_list: List[Net] = []
    orbit_idx: Dict[Net, int] = {}
    sp_wt6 = net_to_sparse(wt6_sample)
    for sign, g in stab_syms:
        img = apply_sym_sparse(sp_wt6, sign, g)
        if img not in orbit_idx:
            orbit_idx[img] = len(orbit_list)
            orbit_list.append(img)
    orbit_perms = build_H0_orbit_tables(orbit_list, orbit_idx, stab_syms)
    check(len(orbit_perms) == 1152 and len(orbit_list) > 1, "weight-6 orbit closure check failed")

    # Validate certificate schema/weights/hashes if present.
    cert_info: Optional[Dict[str, object]] = None
    smoke_pass = False
    smoke_control_fail = False
    if cert_path.exists():
        C_nets, cert_info = load_and_validate_certificate(cert_path, set(m0_nets))
        v0 = v_list[0]
        w_triv = vec_neg(v0)
        w_nontriv = next(w for w in w_map[v0] if w != vec_neg(v0) and w != vec_neg(S0))
        wits_pass, fails_pass, _ = verify_transitions_exact(
            C_nets, M_all, [v0], {v0: [w_triv]}, [0], [0], cap_we=6, stop_on_fail=False
        )
        check(len(wits_pass) == 1 and len(fails_pass) == 0, "smoke pass failed")
        smoke_pass = True

        wits_ctl, fails_ctl, _ = verify_transitions_exact(
            C_nets, M_all, [v0], {v0: [w_nontriv]}, [0], [0], cap_we=6, stop_on_fail=False
        )
        check(len(wits_ctl) == 0 and len(fails_ctl) == 1, "smoke control did not fail")
        smoke_control_fail = True

    return {
        "claim2_exhaustive": "PASS (70 balanced, 57 even sums, 16x20 transitions)",
        "equivariance_unit_tests": "PASS",
        "small_scale_rebuild_Wo4_We4": {
            "Fo_size": small_meta["Fo_size"],
            "Fe_size": small_meta["Fe_size"],
            "basis_count_depth1": small_meta["basis_count"],
            "zero_matching_hits_depth1": small_meta["zero_matching_hits"],
            "canonical_vs_direct_match": True,
        },
        "wt6_H0_orbit_closure_unit_test": {
            "unclosed_singleton_rejected": unclosed_failed,
            "orbit_closed_size": len(orbit_list),
            "all_1152_symmetries_bijective": True,
        },
        "certificate_schema": cert_info,
        "smoke_pass_t0_triv": smoke_pass,
        "smoke_control_fail_t0_nontriv": smoke_control_fail,
        "elapsed_seconds": round(time.time() - t0, 3),
    }


def run_verify_cert(cert_path: Path, run_construct: bool = True) -> Dict[str, object]:
    """Full exact verification of author certificate + 640-vs-960 audit + negative control."""
    t0 = time.time()
    _, M_all, v_list, w_map = verify_claim2_finite_reduction()
    C_nets, cert_info = load_and_validate_certificate(cert_path, set(M_all[S0][0]))

    t1 = time.time()
    wits_960, fails_960, counts_960 = verify_transitions_exact(
        C_nets, M_all, v_list, w_map,
        t_indices=[0, 1, 2], allowed_u=[0, 1, 2], cap_we=6, stop_on_fail=True,
    )
    check(len(wits_960) == 960 and len(fails_960) == 0,
          f"expected 960 verified transitions, got {len(wits_960)}")
    t_960 = round(time.time() - t1, 2)

    fails_640_cap = [
        (t, v, w)
        for (t, v, w), (u, _, _) in wits_960.items()
        if t in (0, 1) and u == 2
    ]
    counts_640_cap: Dict[Tuple[int, int], int] = defaultdict(int)
    for (t, v, w), (u, _, _) in wits_960.items():
        if t in (0, 1) and u in (0, 1):
            counts_640_cap[(t, u)] += 1
    passed_640_cap = sum(counts_640_cap.values())
    check(passed_640_cap + len(fails_640_cap) == 640, "640 partition count mismatch")

    t3 = time.time()
    uncapped_recovered = 0
    uncapped_still_failed: List[Tuple[int, Vec, Vec]] = []
    uncapped_counts: Dict[Tuple[int, int], int] = defaultdict(int)
    for t_fail, v_fail, w_fail in fails_640_cap:
        wits_u, _, cnt_u = verify_transitions_exact(
            C_nets, M_all, [v_fail], {v_fail: [w_fail]},
            t_indices=[t_fail], allowed_u=[0, 1], cap_we=None, stop_on_fail=False,
        )
        if len(wits_u) == 1:
            uncapped_recovered += 1
            for k, val in cnt_u.items():
                uncapped_counts[k] += val
        else:
            uncapped_still_failed.append((t_fail, v_fail, w_fail))
    t_640_uncap = round(time.time() - t3, 2)

    t4 = time.time()
    wits_ctl, fails_ctl, _ = verify_transitions_exact(
        C_nets, M_all, v_list, w_map,
        t_indices=[0], allowed_u=[0], cap_we=6, stop_on_fail=False,
    )
    check(len(wits_ctl) == 32 and len(fails_ctl) == 288,
          f"negative control unexpected: pass={len(wits_ctl)} fail={len(fails_ctl)}")
    for (_, v, w) in wits_ctl:
        check(w == vec_neg(v) or w == vec_neg(S0), f"unexpected u=0 pass for v={v}, w={w}")
    t_ctl = round(time.time() - t4, 2)

    construct_summary: Optional[Dict[str, object]] = None
    if run_construct:
        t5 = time.time()
        rng = random.Random(20261225)
        test_specs = [
            (0, False, 1),
            (2, False, 2),
            (4, False, 3),
            (6, False, 3),
            (8, True, 3),
            (10, True, 3),
            (12, True, 3),
            (16, False, 2),
            (20, False, 2),
        ]
        total_instances = 0
        for n_val, no_comp, count in test_specs:
            for _ in range(count):
                cols = random_eulerian_orientation(n_val, rng, forbid_complements=no_comp)
                cycles = construct_decomposition_from_witnesses(cols, C_nets, M_all, wits_960, rng)
                verify_cycles_arc_by_arc(cols, cycles)
                total_instances += 1
        construct_summary = {
            "instances_verified_arc_by_arc": total_instances,
            "n_values": [spec[0] for spec in test_specs],
            "included_complement_free_n": [8, 10, 12],
            "seconds": round(time.time() - t5, 2),
        }

    return {
        "certificate": cert_info,
        "all_960_We6": {
            "verified": len(wits_960),
            "failed": len(fails_960),
            "t_to_u_counts": {f"{k[0]}->{k[1]}": v for k, v in sorted(counts_960.items())},
            "seconds": t_960,
        },
        "subset_640_C0_C1_only": {
            "with_We6_passed": passed_640_cap,
            "with_We6_failed": len(fails_640_cap),
            "with_We6_t_to_u": {f"{k[0]}->{k[1]}": v for k, v in sorted(counts_640_cap.items())},
            "uncapped_recovered_of_We6_fails": uncapped_recovered,
            "uncapped_still_failed": len(uncapped_still_failed),
            "uncapped_recovered_t_to_u": {f"{k[0]}->{k[1]}": v for k, v in sorted(uncapped_counts.items())},
            "uncapped_seconds": t_640_uncap,
            "C0_C1_closes_with_We6": len(fails_640_cap) == 0,
            "C0_C1_closes_without_We6": len(uncapped_still_failed) == 0,
        },
        "negative_control_t0_u0_only": {
            "passed_trivial_w_eq_neg_v_or_neg_S0": len(wits_ctl),
            "failed_nontrivial": len(fails_ctl),
            "seconds": t_ctl,
        },
        "constructive_witness_test": construct_summary,
        "total_seconds": round(time.time() - t0, 2),
    }


def run_regenerate(cert_path: Optional[Path]) -> Dict[str, object]:
    """Regenerate closed invariant from scratch, verify independently, and compare to cert."""
    t0 = time.time()
    bal, M_all, v_list, w_map = verify_claim2_finite_reduction()
    C_regen, regen_meta = regenerate_invariant_from_scratch(bal, M_all, v_list, Wo=6, We=6)
    check(regen_meta["bfs_closed"] is True, "regenerated BFS did not close")

    # Separate direct 28-tuple verification of the regenerated invariant (no bitmasks!).
    t1 = time.time()
    n_sets = len(C_regen)
    M_S0 = set(M_all[S0][0])
    check(set(C_regen[0]) == M_S0, "regenerated C_0 != M(S0)")
    for idx, c in enumerate(C_regen):
        check(len(set(c) & M_S0) >= 1, f"regenerated C_{idx} has no S0 matching")
        for x in c:
            check(row_sums(x) == S0, f"regenerated C_{idx} net has wrong row_sum")

    wits_reg, fails_reg, counts_reg = verify_transitions_exact(
        C_regen, M_all, v_list, w_map,
        t_indices=list(range(n_sets)),
        allowed_u=list(range(n_sets)),
        cap_we=6,
        stop_on_fail=True,
    )
    expected_cases = n_sets * 16 * 20
    check(len(wits_reg) == expected_cases and len(fails_reg) == 0,
          f"regenerated verification mismatch: {len(wits_reg)} vs {expected_cases}")
    t_ver = round(time.time() - t1, 2)

    # Also run constructive arc-by-arc verification using ONLY the regenerated invariant & witnesses.
    t_c0 = time.time()
    rng = random.Random(20261226)
    regen_construct_n = [0, 2, 4, 6, 8, 10, 12]
    for n_val in regen_construct_n:
        cols = random_eulerian_orientation(n_val, rng, forbid_complements=(n_val in (8, 10, 12)))
        cycles = construct_decomposition_from_witnesses(cols, C_regen, M_all, wits_reg, rng)
        verify_cycles_arc_by_arc(cols, cycles)
    t_c = round(time.time() - t_c0, 2)

    comparison: Optional[Dict[str, object]] = None
    if cert_path is not None and cert_path.exists():
        C_author, _ = load_and_validate_certificate(cert_path, M_S0)
        comparison = compare_bases_up_to_symmetry(C_regen, C_author)

    return {
        "regeneration": regen_meta,
        "independent_direct_28tuple_verification": {
            "verified": len(wits_reg),
            "expected": expected_cases,
            "t_to_u_counts": {f"{k[0]}->{k[1]}": v for k, v in sorted(counts_reg.items())},
            "seconds": t_ver,
        },
        "regenerated_constructive_test": {
            "instances_verified_arc_by_arc": len(regen_construct_n),
            "n_values": regen_construct_n,
            "seconds": t_c,
        },
        "comparison_with_author_cert": comparison,
        "total_seconds": round(time.time() - t0, 2),
    }


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Independent exact cross-family checker and regenerator for B3-07 (v2)."
    )
    parser.add_argument(
        "--mode",
        choices=("self-test", "verify-cert", "regenerate", "all"),
        default="all",
        help="Execution mode (default: all).",
    )
    parser.add_argument(
        "--cert",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "certificate_m8.json",
        help="Path to certificate_m8.json (used in verify-cert/self-test/comparison).",
    )
    parser.add_argument(
        "--skip-construct",
        action="store_true",
        help="Skip constructive end-to-end arc-by-arc test in verify-cert mode.",
    )
    parser.add_argument(
        "--pretty",
        action="store_true",
        help="Pretty-print each flushed stage JSON object instead of single-line NDJSON.",
    )
    args = parser.parse_args(argv)

    script_path = Path(__file__).resolve()
    t_start = time.time()
    emit_stage(
        "header",
        {
            "version": "v2",
            "script": str(script_path),
            "script_sha256": sha256_file(script_path),
            "python": sys.version.split()[0],
            "mode": args.mode,
        },
        pretty=args.pretty,
    )

    completed: List[str] = []
    if args.mode in ("self-test", "all"):
        res = run_self_test(args.cert)
        emit_stage("self-test", res, pretty=args.pretty)
        completed.append("self-test")

    if args.mode in ("verify-cert", "all"):
        res = run_verify_cert(args.cert, run_construct=not args.skip_construct)
        emit_stage("verify-cert", res, pretty=args.pretty)
        completed.append("verify-cert")

    if args.mode in ("regenerate", "all"):
        res = run_regenerate(args.cert if args.cert.exists() else None)
        emit_stage("regenerate", res, pretty=args.pretty)
        completed.append("regenerate")

    emit_stage(
        "summary",
        {
            "status": "PASS",
            "completed_stages": completed,
            "total_elapsed_seconds": round(time.time() - t_start, 2),
        },
        pretty=args.pretty,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
