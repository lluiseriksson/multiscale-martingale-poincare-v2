"""Pytest suite (zero-float, -W error clean) for ARR-2026-6RKVSY9K529RTVRV (v2)."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from verify_zero_float import (  # noqa: E402
    ast_zero_float_audit,
    suite1_martingale_variance_telescoping,
    suite2_three_regime_trichotomy_and_triangular,
    suite3_hierarchical_tree_saturation,
    suite4_z2_gauge_and_gaussian_benchmarks,
    suite5_four_sharp_obstructions,
)


def test_ast_zero_float_guard() -> None:
    res = ast_zero_float_audit(ROOT)
    assert res["violations"] == 0
    assert res["checked_files"] >= 2


def test_suite1_martingale_variance_telescoping() -> None:
    res = suite1_martingale_variance_telescoping()
    assert res["transversal_4d_budget"] == "8/7"
    assert res["balaban_4d_budget"] == "4/3"


def test_suite2_three_regime_trichotomy_and_triangular() -> None:
    res = suite2_three_regime_trichotomy_and_triangular()
    assert res["young_B1_9_opt"] == "9/4"
    assert res["young_B4_9_opt"] == "9"
    assert res["tri_cap_W_gt_1"] == "77/20"


def test_suite3_hierarchical_tree_saturation() -> None:
    res = suite3_hierarchical_tree_saturation()
    assert res["critical_b4_t1_2_N5"] == "19/4"


def test_suite4_z2_gauge_and_gaussian_benchmarks() -> None:
    res = suite4_z2_gauge_and_gaussian_benchmarks()
    assert res["gaussian_v1_cutoff_rho_sq"] == "1/3"
    assert res["bianchi_r1_2_cv_frustrated"] == "1"


def test_suite5_four_sharp_obstructions() -> None:
    res = suite5_four_sharp_obstructions()
    assert res["obs1a_cp_lower_bound"] == "5000/3"
    assert res["obs1b_theta_eff"] == "299/200"
    assert res["obs3_exact_eigenvalue"] == "1/999000"
    assert res["pointwise_ratio_block1_to_global"] == "4"
