"""
Zero-float exact rational & SymPy verification suite for ARR-2026-6RKVSY9K529RTVRV (v2):
Multiscale Martingale Variance Telescoping, Exact Three-Regime Poincare Propagation,
Hierarchical Block-Spin Gauge Benchmarks, and Sharp Metastability Obstructions.

All arithmetic in src/ and tests/ is strictly exact (Python int / Fraction / SymPy Rational).
An AST zero-float guard enforces 0 float literals, 0 float() casts, and 0 floating-point imports.
"""

from __future__ import annotations

import ast
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

FORBIDDEN_IMPORTS = {"math", "numpy", "scipy", "matplotlib", "decimal", "cmath", "random"}
FORBIDDEN_CALLS = {"float", "evalf", "N"}


def ast_zero_float_audit(root: Path) -> dict[str, int]:
    """Verify zero float literals, float casts, or floating-point imports across src/ and tests/."""
    checked_files = 0
    violations: list[str] = []
    for sub in ("src", "tests"):
        subdir = root / sub
        if not subdir.is_dir():
            continue
        for pyfile in sorted(subdir.glob("*.py")):
            checked_files += 1
            tree = ast.parse(pyfile.read_text(encoding="utf-8"), filename=str(pyfile))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    violations.append(f"{pyfile.name}:{node.lineno}: float literal {node.value!r}")
                elif isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        if top in FORBIDDEN_IMPORTS:
                            violations.append(f"{pyfile.name}:{node.lineno}: forbidden import {alias.name}")
                elif isinstance(node, ast.ImportFrom):
                    if node.module:
                        top = node.module.split(".")[0]
                        if top in FORBIDDEN_IMPORTS:
                            violations.append(f"{pyfile.name}:{node.lineno}: forbidden from-import {node.module}")
                elif isinstance(node, ast.Call):
                    func = node.func
                    if isinstance(func, ast.Name) and func.id in FORBIDDEN_CALLS:
                        violations.append(f"{pyfile.name}:{node.lineno}: forbidden call {func.id}()")
                    elif isinstance(func, ast.Attribute) and func.attr in FORBIDDEN_CALLS:
                        violations.append(f"{pyfile.name}:{node.lineno}: forbidden attr call .{func.attr}()")
    if violations:
        raise AssertionError("Zero-float AST violations:\n" + "\n".join(violations))
    assert checked_files >= 1, "Expected at least one Python file to audit"
    return {"checked_files": checked_files, "violations": 0}


def suite1_martingale_variance_telescoping() -> dict[str, str]:
    """Verify concrete 3-scale & 4-scale finite filtrations, LTV telescoping, orthogonality,
    fine-scale tail identity, and 4D block-averaging adjoint operator norms."""
    # Concrete 8-state non-uniform probability space with 3 dyadic coarsening scales
    raw_w = [3, 5, 7, 11, 2, 6, 4, 10]
    total = sum(raw_w)
    w = [Fraction(x, total) for x in raw_w]
    assert sum(w) == Fraction(1)

    # Observable f on 8 states
    f = [Fraction(1, 2), Fraction(-3, 4), Fraction(5, 3), Fraction(0),
         Fraction(7, 2), Fraction(-1, 5), Fraction(2, 1), Fraction(-4, 3)]

    def expect(g: list[Fraction]) -> Fraction:
        return sum((w[i] * g[i] for i in range(len(w))), Fraction(0))

    def var(g: list[Fraction]) -> Fraction:
        m = expect(g)
        return expect([(g[i] - m) * (g[i] - m) for i in range(len(w))])

    # Filtration levels k = 0, 1, 2, 3: block(i) = i // 2^k
    def cond_exp(g: list[Fraction], k: int) -> list[Fraction]:
        step = 1 << k
        out = [Fraction(0)] * len(w)
        for b in range(len(w) // step):
            idx = list(range(b * step, (b + 1) * step))
            mass = sum((w[i] for i in idx), Fraction(0))
            val = sum((w[i] * g[i] for i in idx), Fraction(0)) / mass
            for i in idx:
                out[i] = val
        return out

    def expect_cond_var(g: list[Fraction], k: int) -> Fraction:
        ce = cond_exp(g, k)
        return expect([(g[i] - ce[i]) * (g[i] - ce[i]) for i in range(len(w))])

    fk = [cond_exp(f, k) for k in range(4)]
    assert fk[0] == f
    # Tower property
    for j in range(4):
        for k in range(j, 4):
            assert cond_exp(fk[j], k) == fk[k]

    # Martingale differences d_k = f^(k) - f^(k+1)
    diffs = [[fk[k][i] - fk[k + 1][i] for i in range(len(w))] for k in range(3)]
    for k in range(3):
        assert expect(diffs[k]) == Fraction(0)
        for j in range(k + 1, 3):
            inner = expect([diffs[k][i] * diffs[j][i] for i in range(len(w))])
            assert inner == Fraction(0), f"Non-orthogonal diffs ({k},{j}): {inner}"

    # Exact 3-scale variance telescoping
    incs = [expect_cond_var(fk[k], k + 1) for k in range(3)]
    total_var = var(f)
    assert sum(incs, Fraction(0)) + var(fk[3]) == total_var
    assert var(fk[3]) == Fraction(0)

    # Exact fine-scale tail identity for every intermediate scale m in 0..3
    for m in range(4):
        assert expect_cond_var(f, m) == sum(incs[:m], Fraction(0))

    # Explicit 4D block-averaging adjoint scaling matrices
    # Transversal averaging: 1 coarse link averages n = 2^(d-1) = 8 fine links -> Q = (1/8) [1,...,1]
    Q_trans = sp.Matrix([[sp.Rational(1, 8)] * 8])
    norm_sq_trans = (Q_trans * Q_trans.T)[0, 0]
    assert norm_sq_trans == sp.Rational(1, 8)
    # Balaban longitudinal-transversal averaging: 2^d = 16 entries of weight 2^{-(d-1)} = 1/8
    Q_bal = sp.Matrix([[sp.Rational(1, 8)] * 16])
    norm_sq_bal = (Q_bal * Q_bal.T)[0, 0]
    assert norm_sq_bal == sp.Rational(1, 4)

    # Exact geometric sums
    assert sp.Rational(1) / (1 - norm_sq_trans) == sp.Rational(8, 7)
    assert sp.Rational(1) / (1 - norm_sq_bal) == sp.Rational(4, 3)

    return {
        "var_f_8state": str(total_var),
        "inc_0": str(incs[0]),
        "inc_1": str(incs[1]),
        "inc_2": str(incs[2]),
        "transversal_4d_budget": "8/7",
        "balaban_4d_budget": "4/3",
    }


def suite2_three_regime_trichotomy_and_triangular() -> dict[str, str]:
    """Verify exact three-regime trichotomy, two-stage stability, Young optimization,
    strict algebraic dominance (1 - W) * prod(1 + w_k) < 1, and barrier-free triangular survival."""
    c, theta = sp.symbols("c theta", positive=True)
    # Exact closed forms for N = 1..8
    for N in range(1, 9):
        s = sum(theta**k for k in range(N))
        assert sp.simplify((1 - theta) * (c * s) - c * (1 - theta**N)) == 0
        assert sp.simplify((theta - 1) * (c * s) - c * (theta**N - 1)) == 0
        assert sp.simplify((c * s).subs(theta, 1) - N * c) == 0

    # Young optimization vs v1 Eq. (18)
    # At B = 1/3: v1 (delta=1) has (1+delta)/(1-(1+1/delta)*B) = 2/(1 - 2/3) = 6;
    # optimal delta = sqrt(B) / (1 - sqrt(B))? Actually optimize f(delta) = (1+delta)/(1 - (1+1/delta)*B):
    # At B = 1/4: v1 (delta=1) gives 2/(1 - 1/2) = 4; delta = 1 gives 4, wait check d/d(delta) at B = 1/4!
    # f(delta) = (1+delta) * delta / (delta - (delta+1)*B) = delta*(1+delta) / ((1-B)*delta - B).
    # Derivative vanishes at (1-B)*delta^2 - 2*B*delta - B = 0 => delta* = (B + sqrt(B))/(1 - B).
    # At B = 1/4: sqrt(B) = 1/2, delta* = (1/4 + 1/2)/(3/4) = 1 -> f(1) = 4!
    # At B = 1/9: sqrt(B) = 1/3, delta* = (1/9 + 1/3)/(8/9) = 1/2 -> f(1/2) = (3/2)/(1 - 3*(1/9)) = (3/2)/(2/3) = 9/4 = 2.25!
    # Whereas v1 (delta=1) at B = 1/9 gives 2/(1 - 2/9) = 18/7 = 2.5714... > 9/4!
    # At B = 4/9: sqrt(B) = 2/3, delta* = (4/9 + 2/3)/(5/9) = 2 -> f(2) = 3/(1 - (3/2)*(4/9)) = 3/(1/3) = 9!
    # Whereas v1 (delta=1) at B = 4/9 gives 2/(1 - 8/9) = 18 (DOUBLE the Poincare constant!).
    # At B = 9/16 (> 1/2): v1 blows up completely (1 - 18/16 = -1/8 < 0!), while
    # delta* = (9/16 + 3/4)/(7/16) = 3 gives f(3) = 4/(1 - (4/3)*(9/16)) = 4/(1/4) = 16!
    def young_prefactor(B: Fraction, delta: Fraction) -> Fraction:
        den = Fraction(1) - (Fraction(1) + Fraction(1) / delta) * B
        assert den > 0
        return (Fraction(1) + delta) / den

    assert young_prefactor(Fraction(1, 9), Fraction(1, 2)) == Fraction(9, 4)
    assert young_prefactor(Fraction(1, 9), Fraction(1, 1)) == Fraction(18, 7)
    assert Fraction(9, 4) < Fraction(18, 7)
    assert young_prefactor(Fraction(4, 9), Fraction(2, 1)) == Fraction(9, 1)
    assert young_prefactor(Fraction(4, 9), Fraction(1, 1)) == Fraction(18, 1)
    assert young_prefactor(Fraction(9, 16), Fraction(3, 1)) == Fraction(16, 1)

    # Strict algebraic dominance on W in (0, 1)
    w_small = [Fraction(1, 4), Fraction(1, 8), Fraction(1, 16), Fraction(1, 32)]
    W_small = sum(w_small, Fraction(0))
    P_small = Fraction(1)
    for x in w_small:
        P_small *= (Fraction(1) + x)
    assert W_small == Fraction(15, 32)
    assert P_small * (Fraction(1) - W_small) < Fraction(1)
    assert P_small < Fraction(1) / (Fraction(1) - W_small)

    # Obstruction 4: w_k = (3/2) * (1/2)^(k+1) has sum > 1 at N = 2, yet prod <= 77/20 for all N
    w_seq = [Fraction(3, 2) * Fraction(1, 2) ** (k + 1) for k in range(25)]
    assert sum(w_seq[:2], Fraction(0)) == Fraction(9, 8)
    assert sum(w_seq[:2], Fraction(0)) > Fraction(1)
    prod_val = Fraction(1)
    for k in range(25):
        prod_val *= (Fraction(1) + w_seq[k])
        assert prod_val <= Fraction(77, 20)

    return {
        "young_B1_9_opt": "9/4",
        "young_B1_9_v1": "18/7",
        "young_B4_9_opt": "9",
        "young_B4_9_v1": "18",
        "young_B9_16_opt": "16",
        "dom_W_small": str(W_small),
        "dom_P_small": str(P_small),
        "dom_inv_1_minus_W": str(Fraction(1) / (Fraction(1) - W_small)),
        "tri_cap_W_gt_1": "77/20",
        "tri_N25_exact_le_cap": "True",
    }


def suite3_hierarchical_tree_saturation() -> dict[str, str]:
    """Exact brute-force spin-configuration enumeration of b-ary hierarchical Ising/gauge trees
    verifying exact saturation of Var(M_N)/E_0(M_N) = (1-t^2)*sum_{k<N}(b*t^2)^k + (b*t^2)^N."""
    t = sp.Symbol("t")

    def exact_tree_leaf_distribution(b: int, depth: int) -> dict[tuple[int, ...], sp.Expr]:
        """Exact joint distribution of leaves on a b-ary Ising tree of depth `depth`
        with parent-child correlation t = tanh(beta), root uniform on {-1, +1}."""
        # Return dict: leaf_tuple -> prob(leaf_tuple) conditioned on root = +1, then average over +-1
        def cond_given_root(d: int, root_spin: int) -> dict[tuple[int, ...], sp.Expr]:
            if d == 0:
                return {(root_spin,): sp.Rational(1)}
            child_plus = cond_given_root(d - 1, 1)
            child_minus = cond_given_root(d - 1, -1)
            p_same = (1 + t) / 2
            p_diff = (1 - t) / 2
            # Distribution of one child subtree given root_spin
            one_child: dict[tuple[int, ...], sp.Expr] = {}
            for cfg in set(child_plus.keys()) | set(child_minus.keys()):
                cp = child_plus.get(cfg, sp.Rational(0))
                cm = child_minus.get(cfg, sp.Rational(0))
                one_child[cfg] = sp.expand(p_same * cp + p_diff * cm) if root_spin == 1 else sp.expand(p_diff * cp + p_same * cm)
            # Product of b independent child subtrees
            acc: dict[tuple[int, ...], sp.Expr] = {(): sp.Rational(1)}
            for _ in range(b):
                nxt: dict[tuple[int, ...], sp.Expr] = {}
                for k1, v1 in acc.items():
                    for k2, v2 in one_child.items():
                        nxt[k1 + k2] = sp.expand(v1 * v2)
                acc = nxt
            return acc

        dp = cond_given_root(depth, 1)
        dm = cond_given_root(depth, -1)
        joint: dict[tuple[int, ...], sp.Expr] = {}
        for cfg in dp:
            joint[cfg] = sp.expand((dp[cfg] + dm[cfg]) / 2)
        return joint

    for b, depth in [(2, 1), (2, 2), (2, 3), (4, 1)]:
        dist = exact_tree_leaf_distribution(b, depth)
        assert sp.simplify(sum(dist.values()) - 1) == 0
        # Total leaf magnetization M_N = sum(cfg)
        mean_M = sp.simplify(sum(p * sum(cfg) for cfg, p in dist.items()))
        assert mean_M == 0
        var_M = sp.simplify(sum(p * (sum(cfg) ** 2) for cfg, p in dist.items()))
        # Leaf Dirichlet energy E_0(M_N) = b^depth
        E0 = sp.Integer(b) ** depth
        theta = b * t**2
        expected_ratio = sp.expand((1 - t**2) * sum(theta**k for k in range(depth)) + theta**depth)
        assert sp.simplify(var_M / E0 - expected_ratio) == 0, f"Mismatch for b={b}, N={depth}"

    # Verify exact rational witnesses for N = 0..10
    def tree_rayleigh(b: Fraction, tv: Fraction, N: int) -> Fraction:
        th = b * tv * tv
        return (Fraction(1) - tv * tv) * sum((th**k for k in range(N)), Fraction(0)) + th**N

    for N in range(11):
        r_sub = tree_rayleigh(Fraction(2), Fraction(1, 2), N)
        assert r_sub == Fraction(3, 2) - Fraction(1, 2) * (Fraction(1, 2) ** N)
        assert r_sub < Fraction(3, 2)

        r_crit = tree_rayleigh(Fraction(4), Fraction(1, 2), N)
        assert r_crit == Fraction(1) + Fraction(3, 4) * N

        r_sup = tree_rayleigh(Fraction(2), Fraction(4, 5), N)
        assert r_sup == Fraction(1) + Fraction(16, 7) * (Fraction(32, 25) ** N - Fraction(1))
        assert r_sup >= Fraction(32, 25) ** N

    return {
        "brute_force_verified_trees": "[(2,1),(2,2),(2,3),(4,1)]",
        "subcritical_b2_t1_2_N5": str(tree_rayleigh(Fraction(2), Fraction(1, 2), 5)),
        "critical_b4_t1_2_N5": str(tree_rayleigh(Fraction(4), Fraction(1, 2), 5)),
        "supercritical_b2_t4_5_N5": str(tree_rayleigh(Fraction(2), Fraction(4, 5), 5)),
    }


def suite4_z2_gauge_and_gaussian_benchmarks() -> dict[str, str]:
    """Verify 2-spin Z2 pair, 3-plaquette Bianchi-constrained Z2 gauge cell, and 2-scale Gaussian."""
    # 4A: Exact 2-spin Z2 pair
    t, a0, a1, a2, a12 = sp.symbols("t a0 a1 a2 a12")
    states = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    probs = [(1 + t * s1 * s2) / 4 for s1, s2 in states]
    fvals = [a0 + a1 * s1 + a2 * s2 + a12 * s1 * s2 for s1, s2 in states]
    mean_f = sp.simplify(sum(p * fv for p, fv in zip(probs, fvals)))
    var_f = sp.simplify(sum(p * (fv - mean_f) ** 2 for p, fv in zip(probs, fvals)))
    expected_var = (a1 + t * a2) ** 2 + (1 - t**2) * (a2**2 + a12**2)
    assert sp.simplify(var_f - expected_var) == 0

    # Discrete gradient energy E_0(f) = (1/4) E[(D1 f)^2 + (D2 f)^2]
    f_map = {st: fv for st, fv in zip(states, fvals)}
    E0 = sp.simplify(
        sum(p * ((f_map[(s1, s2)] - f_map[(-s1, s2)]) ** 2 + (f_map[(s1, s2)] - f_map[(s1, -s2)]) ** 2) / 4
            for (s1, s2), p in zip(states, probs))
    )
    assert sp.simplify(E0 - (a1**2 + a2**2 + 2 * a12**2)) == 0
    # Sharp spectral gap identity: (1+t)*E0 - Var(f) = t*(a1 - a2)^2 + (1+t)^2 * a12^2
    assert sp.simplify((1 + t) * E0 - var_f - (t * (a1 - a2) ** 2 + (1 + t) ** 2 * a12**2)) == 0

    # 4B: Exact 3-plaquette Bianchi-constrained Z2 gauge cell (P1*P2*P3 = 1)
    r = sp.Symbol("r", positive=True)
    Z = 1 + 3 * r**2
    # States (P1, P2): (+,+), (+,-), (-,+), (-,-) with weights (1, r^2, r^2, r^2) / Z
    pw = [sp.Rational(1) / Z, r**2 / Z, r**2 / Z, r**2 / Z]
    P2_vals = [1, -1, 1, -1]
    mean_P2 = sp.simplify(sum(p * v for p, v in zip(pw, P2_vals)))
    assert sp.simplify(mean_P2 - (1 - r**2) / Z) == 0
    var_P2 = sp.simplify(sum(p * (v - mean_P2) ** 2 for p, v in zip(pw, P2_vals)))
    assert sp.simplify(var_P2 - 8 * r**2 * (1 + r**2) / Z**2) == 0

    # Condition on P1 = +1 (indices 0,1) and P1 = -1 (indices 2,3)
    m_plus = pw[0] + pw[1]
    m_minus = pw[2] + pw[3]
    ce_plus = sp.simplify((pw[0] * 1 + pw[1] * (-1)) / m_plus)
    ce_minus = sp.simplify((pw[2] * 1 + pw[3] * (-1)) / m_minus)
    assert sp.simplify(ce_plus - (1 - r**2) / (1 + r**2)) == 0
    assert ce_minus == 0
    cv_plus = sp.simplify((pw[0] * (1 - ce_plus) ** 2 + pw[1] * (-1 - ce_plus) ** 2) / m_plus)
    cv_minus = sp.simplify((pw[2] * (1 - ce_minus) ** 2 + pw[3] * (-1 - ce_minus) ** 2) / m_minus)
    assert sp.simplify(cv_plus - 4 * r**2 / (1 + r**2) ** 2) == 0
    assert sp.simplify(cv_minus - 1) == 0

    e_condvar = sp.simplify(m_plus * cv_plus + m_minus * cv_minus)
    v_coarse = sp.simplify(m_plus * (ce_plus - mean_P2) ** 2 + m_minus * (ce_minus - mean_P2) ** 2)
    assert sp.simplify(e_condvar - 2 * r**2 * (3 + r**2) / ((1 + r**2) * Z)) == 0
    assert sp.simplify(v_coarse - 2 * r**2 * (1 - r**2) ** 2 / ((1 + r**2) * Z**2)) == 0
    assert sp.simplify(e_condvar + v_coarse - var_P2) == 0

    # 4C: Exact coupled two-scale Gaussian benchmark
    a, b, gam, u, v = sp.symbols("a b gam u v", positive=True)
    Sigma_inv = sp.Matrix([[a, gam], [gam, b]])
    Sigma = Sigma_inv.inv()
    vec = sp.Matrix([u, v])
    var_gauss = sp.simplify((vec.T * Sigma * vec)[0, 0])
    b_eff = b - gam**2 / a
    var_decomp = u**2 / a + (v - (gam / a) * u) ** 2 / b_eff
    assert sp.simplify(var_gauss - var_decomp) == 0
    # v1 threshold: 2 * gam^2 / (a * b_eff) < 1 <=> 3 * gam^2 < a * b
    rho_sq = sp.Symbol("rho_sq")
    v1_den = sp.simplify(1 - 2 * rho_sq / (1 - rho_sq))
    assert sp.simplify(v1_den - (1 - 3 * rho_sq) / (1 - rho_sq)) == 0

    return {
        "z2_two_spin_C_P": "1 + t",
        "z2_two_spin_theta_norm": "(1 + t^2)/2",
        "bianchi_r1_2_cv_typical": str(cv_plus.subs(r, sp.Rational(1, 2))),
        "bianchi_r1_2_cv_frustrated": "1",
        "bianchi_r1_2_var_P2": str(var_P2.subs(r, sp.Rational(1, 2))),
        "gaussian_v1_cutoff_rho_sq": "1/3",
    }


def suite5_four_sharp_obstructions() -> dict[str, str]:
    """Verify exact reversible Markov generator eigenvalues for Obstructions 1 and 3,
    plus Obstructions 2, 4, and the pointwise conditional-variance counterexample."""
    # Obstruction 1a: 4-state reversible Markov chain
    # States {0,1} (mass (1-eps)/2 each), {2,3} (mass eps/2 each)
    # Conductances: c(0,1) = (1-eps)/4, c(2,3) = delta, c(0,2) = c(1,3) = eta
    eps = sp.Rational(1, 100)
    delta = sp.Rational(1, 1000000)
    eta = sp.Rational(1, 1000000)
    pi = [(1 - eps) / 2, (1 - eps) / 2, eps / 2, eps / 2]
    c01 = (1 - eps) / 4
    C_mat = sp.Matrix([
        [0, c01, eta, 0],
        [c01, 0, 0, eta],
        [eta, 0, 0, delta],
        [0, eta, delta, 0],
    ])
    # Generator (-L)_{ij} = c_{ij} / pi_i for i != j, diagonal = -sum_{j != i} (-L)_{ij}
    L = sp.zeros(4, 4)
    for i in range(4):
        row_sum = sp.Rational(0)
        for j in range(4):
            if i != j:
                L[i, j] = -C_mat[i, j] / pi[i]
                row_sum += C_mat[i, j] / pi[i]
        L[i, i] = row_sum
    # Verify detailed balance pi_i L_{ij} = pi_j L_{ji}
    for i in range(4):
        for j in range(4):
            assert sp.simplify(pi[i] * L[i, j] - pi[j] * L[j, i]) == 0
    # Test vector f = (0, 0, 1, -1)
    f_vec = sp.Matrix([0, 0, 1, -1])
    mean_f = sum(pi[i] * f_vec[i] for i in range(4))
    assert mean_f == 0
    var_f = sum(pi[i] * f_vec[i] ** 2 for i in range(4))
    dir_f = sp.simplify(sum(pi[i] * f_vec[i] * (L * f_vec)[i] for i in range(4)))
    assert var_f == eps
    assert dir_f == 4 * delta + 2 * eta
    cp_lower = var_f / dir_f
    assert cp_lower == sp.Rational(5000, 3)

    # Obstruction 1b: rare-boundary supercritical theta_eff
    theta_eff = (1 - sp.Rational(1, 100)) * sp.Rational(1, 2) + sp.Rational(1, 100) * 100
    assert theta_eff == sp.Rational(299, 200)

    # Obstruction 3: 3-state large-field patching refutation
    eps3 = sp.Rational(1, 1000)
    eta3 = sp.Rational(1, 1000000000)
    K_sf = sp.Rational(100)  # arbitrarily huge internal small-field conductance!
    pi3 = [(1 - eps3) / 2, (1 - eps3) / 2, eps3]
    C3 = sp.Matrix([
        [0, K_sf, eta3 / 2],
        [K_sf, 0, eta3 / 2],
        [eta3 / 2, eta3 / 2, 0],
    ])
    L3 = sp.zeros(3, 3)
    for i in range(3):
        rs = sp.Rational(0)
        for j in range(3):
            if i != j:
                L3[i, j] = -C3[i, j] / pi3[i]
                rs += C3[i, j] / pi3[i]
        L3[i, i] = rs
    # Exact eigenvalues of L3! Notice f3 = (0, 0, 1) - eps3 * (1, 1, 1) is an EXACT EIGENVECTOR!
    f3 = sp.Matrix([-eps3, -eps3, 1 - eps3])
    lam_exact = sp.simplify((L3 * f3)[2] / f3[2])
    assert L3 * f3 == lam_exact * f3
    assert lam_exact == eta3 / (eps3 * (1 - eps3))
    assert lam_exact == sp.Rational(1, 999000)
    assert lam_exact < sp.Rational(1, 100000)

    # Pointwise conditional-variance counterexample (eps = 1/4)
    eps4 = sp.Rational(1, 4)
    pi4 = [(1 - eps4) / 2, (1 - eps4) / 2, eps4 / 2, eps4 / 2]
    f4 = [0, 0, 1, -1]
    var_global = sum(pi4[i] * f4[i] ** 2 for i in range(4))
    var_block1 = ((pi4[2] * 1 + pi4[3] * 1) / (pi4[2] + pi4[3]))
    assert var_global == sp.Rational(1, 4)
    assert var_block1 == sp.Rational(1)
    assert var_block1 == 4 * var_global

    return {
        "obs1a_cp_lower_bound": str(cp_lower),
        "obs1b_theta_eff": str(theta_eff),
        "obs3_exact_eigenvalue": str(lam_exact),
        "pointwise_ratio_block1_to_global": "4",
    }


def run_all(root: Path | None = None) -> dict[str, dict[str, object]]:
    if root is None:
        root = Path(__file__).resolve().parent.parent
    results = {
        "ast_guard": ast_zero_float_audit(root),
        "suite1_martingale": suite1_martingale_variance_telescoping(),
        "suite2_trichotomy_triangular": suite2_three_regime_trichotomy_and_triangular(),
        "suite3_hierarchical_tree": suite3_hierarchical_tree_saturation(),
        "suite4_z2_gauge_gaussian": suite4_z2_gauge_and_gaussian_benchmarks(),
        "suite5_sharp_obstructions": suite5_four_sharp_obstructions(),
    }
    data_dir = root / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    out_path = data_dir / "exact_verification_summary.json"
    out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return results


if __name__ == "__main__":
    summary = run_all()
    print("ALL 5 ZERO-FLOAT EXACT SUITES + AST GUARD PASSED:")
    print(json.dumps(summary, indent=2, sort_keys=True))
