"""
Segregated deterministic plotting script (outside src/ and tests/) generating three
publication-grade vector PDF figures for ARR-2026-6RKVSY9K529RTVRV (v2).
"""

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})


def make_fig1() -> None:
    """Three-regime multiscale Poincare constant & exact b-ary tree magnetization saturation."""
    Ns = np.arange(0, 13)

    def tree_rayleigh(b: float, t: float, N_arr: np.ndarray) -> np.ndarray:
        th = b * t * t
        out = []
        for n in N_arr:
            s = sum(th**k for k in range(int(n)))
            out.append((1.0 - t * t) * s + th**int(n))
        return np.array(out)

    r_sub = tree_rayleigh(2.0, 0.5, Ns)     # theta = 1/2
    r_crit = tree_rayleigh(4.0, 0.5, Ns)    # theta = 1
    r_sup = tree_rayleigh(2.0, 0.8, Ns)     # theta = 32/25 = 1.28

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Left: C_P^(N) vs N (log scale)
    ax1.semilogy(Ns, r_sub, "o-", color="#1b6ca8", lw=2.0, ms=5,
                 label=r"Subcritical ($b=2, t=\frac{1}{2}$, $\theta=\frac{1}{2}$)")
    ax1.axhline(1.5, color="#1b6ca8", ls="--", lw=1.2, alpha=0.8,
                label=r"Uniform cap $C_P^{(\infty)} = \frac{3}{2}$")
    ax1.semilogy(Ns, r_crit, "s-", color="#d97706", lw=2.0, ms=5,
                 label=r"Critical ($b=4, t=\frac{1}{2}$, $\theta=1$): $1 + \frac{3}{4}N$")
    ax1.semilogy(Ns, r_sup, "^-", color="#b91c1c", lw=2.0, ms=5,
                 label=r"Supercritical ($b=2, t=\frac{4}{5}$, $\theta=\frac{32}{25}$)")
    ax1.set_xlabel(r"Multiscale depth $N$")
    ax1.set_ylabel(r"Exact Rayleigh ratio $\mathrm{Var}(M_N)/\mathcal{E}_0(M_N)$")
    ax1.set_title(r"(a) Three-Regime Saturation on $b$-ary Tree")
    ax1.set_xticks(Ns[::2])
    ax1.grid(True, which="both", ls=":", alpha=0.35)
    ax1.legend(frameon=False, loc="upper left")

    # Right: Induced spectral gap lambda_gap^(N) = 1 / R_N
    ax2.semilogy(Ns, 1.0 / r_sub, "o-", color="#1b6ca8", lw=2.0, ms=5,
                 label=r"Subcritical: $\lambda_{\mathrm{gap}}^{(N)} > \frac{2}{3}$ (uniform)")
    ax2.axhline(2.0 / 3.0, color="#1b6ca8", ls="--", lw=1.2, alpha=0.8)
    ax2.semilogy(Ns, 1.0 / r_crit, "s-", color="#d97706", lw=2.0, ms=5,
                 label=r"Critical: $\lambda_{\mathrm{gap}}^{(N)} = (1+\frac{3}{4}N)^{-1}$")
    ax2.semilogy(Ns, 1.0 / r_sup, "^-", color="#b91c1c", lw=2.0, ms=5,
                 label=r"Supercritical: $\lambda_{\mathrm{gap}}^{(N)} \leq (\frac{25}{32})^N$")
    ax2.set_xlabel(r"Multiscale depth $N$")
    ax2.set_ylabel(r"Spectral-gap upper bound $1 / R_N$")
    ax2.set_title(r"(b) Induced Multiscale Spectral-Gap Trichotomy")
    ax2.set_xticks(Ns[::2])
    ax2.grid(True, which="both", ls=":", alpha=0.35)
    ax2.legend(frameon=False, loc="lower left")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_three_regime_trichotomy.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """Global absorption (v1 Eq. 18) vs Young-optimized vs Barrier-free Triangular Product,
    plus two-scale Gaussian benchmark across rho^2 in [0, 1)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Left: amplification factor vs total commutator weight W for geometric sequence w_k = W * 2^{-(k+1)}
    W_sub = np.linspace(0.01, 0.92, 180)
    W_all = np.linspace(0.01, 2.0, 260)

    v1_abs = 1.0 / (1.0 - W_sub)
    tri_prod = []
    for W in W_all:
        p = 1.0
        for k in range(30):
            p *= (1.0 + W * (0.5 ** (k + 1)))
        tri_prod.append(p)
    tri_prod = np.array(tri_prod)

    ax1.plot(W_sub, v1_abs, "--", color="#b91c1c", lw=2.0,
             label=r"v1 Eq. (18) absorption $(1 - W)^{-1}$ (diverges at $W=1$)")
    ax1.plot(W_all, tri_prod, "-", color="#1b6ca8", lw=2.2,
             label=r"Triangular product $\prod_{k\geq 1}(1 + W \cdot 2^{-k})$")
    ax1.axvline(1.0, color="#6b7280", ls=":", lw=1.3, label=r"v1 barrier $W = 1$")
    ax1.plot([1.5], [3.437], "o", color="#0f766e", ms=6,
             label=r"Witness $W = \frac{3}{2}$: exact cap $\leq \frac{77}{20} = 3.85$")
    ax1.set_xlim(0.0, 2.0)
    ax1.set_ylim(1.0, 12.0)
    ax1.set_xlabel(r"Total commutator weight $W = \sum_k w_k$")
    ax1.set_ylabel(r"Global Poincare amplification factor")
    ax1.set_title(r"(a) Triangular Closure vs. v1 Global Absorption")
    ax1.grid(True, ls=":", alpha=0.35)
    ax1.legend(frameon=False, loc="upper left", fontsize=8.0)

    # Right: Two-scale Gaussian benchmark across rho^2 = gamma^2 / (a b) in [0, 0.9)
    rho2_v1 = np.linspace(0.0, 0.315, 120)
    rho2_all = np.linspace(0.0, 0.85, 220)
    # Using a = b = 1, b_eff = 1 - rho^2, C_1 / b_eff = rho^2 / (1 - rho^2)
    # v1 Eq. (18): (2 / b_eff) / (1 - 2 rho^2 / (1 - rho^2)) = 2 / (1 - 3 rho^2)
    cp_v1 = 2.0 / (1.0 - 3.0 * rho2_v1)
    # Triangular with delta = 1: (1 + 2 rho^2/(1 - rho^2)) * (1 + 2/(1 - rho^2))?
    # Better: normalize with V0 <= u^2/a and V1 <= (2/b_eff) v^2 + (2 rho^2/(1-rho^2)) V0
    # So total Poincare constant C_P^tri = (1 + 2 rho^2/(1 - rho^2)) * max(1, 2/(1 - rho^2))
    cp_tri = (1.0 + 2.0 * rho2_all / (1.0 - rho2_all)) * (2.0 / (1.0 - rho2_all))
    # Exact largest eigenvalue of Sigma = 1 / (1 - sqrt(rho^2))
    cp_exact = 1.0 / (1.0 - np.sqrt(rho2_all))

    ax2.semilogy(rho2_v1, cp_v1, "--", color="#b91c1c", lw=2.0,
                 label=r"v1 Eq. (18): $2/(1 - 3\rho^2)$ (fails $\rho^2 \geq \frac{1}{3}$)")
    ax2.axvline(1.0 / 3.0, color="#b91c1c", ls=":", lw=1.2, alpha=0.7)
    ax2.semilogy(rho2_all, cp_tri, "-", color="#1b6ca8", lw=2.2,
                 label=r"Triangular bound (valid $\forall \rho^2 \in [0, 1)$)")
    ax2.semilogy(rho2_all, cp_exact, "-.", color="#0f766e", lw=1.8,
                 label=r"Exact Gaussian $C_P = (1 - |\rho|)^{-1}$")
    ax2.set_xlim(0.0, 0.85)
    ax2.set_ylim(1.0, 500.0)
    ax2.set_xlabel(r"Squared cross-scale correlation $\rho^2 = \gamma^2 / (ab)$")
    ax2.set_ylabel(r"Two-scale Gaussian Poincare constant bound")
    ax2.set_title(r"(b) Two-Scale Gaussian Domain: v1 Cutoff $\rho^2 = \frac{1}{3}$")
    ax2.grid(True, which="both", ls=":", alpha=0.35)
    ax2.legend(frameon=False, loc="upper left", fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_triangular_vs_v1_absorption.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Sharp metastability & large-field patching obstructions."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Left: Rare-boundary supercritical effective pushforward theta_eff(eps)
    eps_arr = np.linspace(0.0, 0.03, 200)
    for th_rare, col, lbl in [
        (25.0, "#1b6ca8", r"$\theta_{\mathrm{rare}} = 25$ (crosses at $\varepsilon \approx 0.0204$)"),
        (50.0, "#d97706", r"$\theta_{\mathrm{rare}} = 50$ (crosses at $\varepsilon \approx 0.0101$)"),
        (100.0, "#b91c1c", r"$\theta_{\mathrm{rare}} = 100$ ($\varepsilon=0.01 \Rightarrow \theta_{\mathrm{eff}}=\frac{299}{200}$)"),
    ]:
        th_eff = (1.0 - eps_arr) * 0.5 + eps_arr * th_rare
        ax1.plot(eps_arr * 100.0, th_eff, lw=2.0, color=col, label=lbl)
    ax1.axhline(1.0, color="#111827", ls="--", lw=1.3, label=r"Critical threshold $\theta_{\mathrm{eff}} = 1$")
    ax1.plot([1.0], [299.0 / 200.0], "o", color="#b91c1c", ms=6)
    ax1.set_xlabel(r"Rare boundary probability $\varepsilon$ (\%)")
    ax1.set_ylabel(r"Effective pushforward $\theta_{\mathrm{eff}} = (1-\varepsilon)\theta_{\mathrm{typ}} + \varepsilon\theta_{\mathrm{rare}}$")
    ax1.set_title(r"(a) Obstruction 1b: Rare-Boundary $\theta_{\mathrm{eff}} > 1$ ($\theta_{\mathrm{typ}} = \frac{1}{2}$)")
    ax1.set_ylim(0.3, 2.5)
    ax1.grid(True, ls=":", alpha=0.35)
    ax1.legend(frameon=False, loc="upper left", fontsize=7.8)

    # Right: Obstruction 3 (v1 Thm 3.1 refutation): spectral gap ceiling eta / (eps(1-eps)) vs eta
    eta_arr = np.logspace(-10, -4, 200)
    for eps_val, col, lbl in [
        (1e-3, "#b91c1c", r"$\varepsilon = 10^{-3}$ ($\mu(\Omega_{\mathrm{sf}})=0.999$)"),
        (1e-2, "#d97706", r"$\varepsilon = 10^{-2}$ ($\mu(\Omega_{\mathrm{sf}})=0.99$)"),
        (1e-1, "#1b6ca8", r"$\varepsilon = 10^{-1}$ ($\mu(\Omega_{\mathrm{sf}})=0.90$)"),
    ]:
        gap = eta_arr / (eps_val * (1.0 - eps_val))
        ax2.loglog(eta_arr, gap, lw=2.0, color=col, label=lbl)
    ax2.axhline(1.0, color="#0f766e", ls="--", lw=1.3,
                label=r"v1 Thm. 3.1 claimed $c_{\mathrm{sf}}(1 - O(\varepsilon)) \approx 1$")
    ax2.plot([1e-9], [1.0 / 999000.0], "o", color="#b91c1c", ms=6,
             label=r"Witness: $\lambda_{\mathrm{gap}} = \frac{1}{999000} < 10^{-5}$")
    ax2.set_xlabel(r"Large-field escape conductance $\eta$")
    ax2.set_ylabel(r"Exact 3-state spectral gap $\lambda_{\mathrm{gap}} = \eta / [\varepsilon(1-\varepsilon)]$")
    ax2.set_title(r"(b) Obstruction 3: Refutation of v1 Theorem 3.1")
    ax2.grid(True, which="both", ls=":", alpha=0.35)
    ax2.legend(frameon=False, loc="lower right", fontsize=7.8)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_metastability_obstructions.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector figures cleanly in", FIG_DIR)
