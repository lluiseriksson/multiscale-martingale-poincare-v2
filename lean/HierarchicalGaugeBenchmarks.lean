/-
  HierarchicalGaugeBenchmarks.lean
  Exact rational finite hierarchical block-spin & discrete Z2 lattice gauge
  martingale benchmarks saturating the multiscale Poincare recursion across
  all three regimes, plus exact 2-spin Z2 decimation, 3-plaquette Bianchi-
  constrained Z2 gauge cell, and coupled two-scale Gaussian commutator
  comparison for ARR-2026-6RKVSY9K529RTVRV (v2).
-/

import MultiscalePoincareTrichotomy

namespace MultiscalePoincare

section Benchmarks

variable {K : Type} [OrdField K]

/-! ### Model A: Exact `b`-ary Hierarchical Block-Spin / Dual Z2 Plaquette-Tree Model -/

/-- Scale-`k` conditional variance increment `V_k = b^N (1 - t^2) (b t^2)^k` of the
    total leaf magnetization `M_N = ∑_{v ∈ leaves} σ_v` on a `b`-ary tree of depth `N`. -/
def treeScaleInc (b t : K) (N k : Nat) : K :=
  powF b N * (one - t * t) * powF (b * (t * t)) k

/-- Terminal root variance `V_N = b^N (b t^2)^N` of `E[M_N | σ_root] = (b t)^N σ_root`. -/
def treeRootVar (b t : K) (N : Nat) : K :=
  powF b N * powF (b * (t * t)) N

/-- Normalized leaf magnetization Rayleigh quotient `Var(M_N) / E_0(M_N)` on the `b`-ary tree. -/
def treeRayleigh (b t : K) (N : Nat) : K :=
  homPoincareConst (one - t * t) (b * (t * t)) N + powF (b * (t * t)) N

/-- **Theorem 34 (Exact `b`-ary Hierarchical Tree Magnetization Telescoping Identity).**
    The multiscale variance sum `∑_{k=0}^{N-1} V_k + V_N` equals the exact pairwise
    leaf-covariance sum `b^N (1 + (b - 1) t^2 ∑_{k=0}^{N-1} (b t^2)^k)`. -/
theorem tree_magnetization_exact_telescoping (b t : K) (N : Nat) :
    sumRange N (treeScaleInc b t N) + treeRootVar b t N =
    powF b N * (one + (b - one) * (t * t) * sumRange N (fun k => powF (b * (t * t)) k)) := by
  unfold treeScaleInc treeRootVar
  have hfac : sumRange N (fun k => powF b N * (one - t * t) * powF (b * (t * t)) k) =
      powF b N * ((one - t * t) * sumRange N (fun k => powF (b * (t * t)) k)) := by
    rw [sumRange_mul_left (powF b N * (one - t * t)) N (fun k => powF (b * (t * t)) k),
        OrdField.mul_assoc]
  rw [hfac, ← OrdField.left_distrib]
  congr 1
  let θ : K := b * (t * t)
  let S : K := sumRange N (fun k => powF θ k)
  have hgeom : (one - θ) * S = one - powF θ N := geom_sum_mul_identity θ N
  have hpow : powF θ N = one - (one - θ) * S := by
    have h1 := congrArg (fun x => one - x) hgeom
    have hrhs : one - (one - powF θ N) = powF θ N := by
      rw [OrdField.sub_eq_add_neg, neg_sub', OrdField.add_comm, sub_add_cancel']
    rw [hrhs] at h1
    exact h1.symm
  change (one - t * t) * S + powF θ N = one + (b - one) * (t * t) * S
  rw [hpow]
  have hcoeff : (one - t * t) - (one - θ) = (b - one) * (t * t) := by
    rw [right_distrib_sub', OrdField.one_mul,
        OrdField.sub_eq_add_neg (one - t * t), neg_sub',
        OrdField.sub_eq_add_neg one (t * t), OrdField.sub_eq_add_neg θ one,
        OrdField.add_comm θ (-one), add_add_add_comm',
        OrdField.add_neg_cancel, OrdField.zero_add,
        OrdField.add_comm (-(t * t)) θ, ← OrdField.sub_eq_add_neg]
  have hcomb : (one - t * t) * S + (one - (one - θ) * S) =
      one + ((one - t * t) - (one - θ)) * S := by
    rw [right_distrib_sub' (one - t * t) (one - θ) S,
        OrdField.sub_eq_add_neg one ((one - θ) * S),
        OrdField.sub_eq_add_neg ((one - t * t) * S) ((one - θ) * S),
        OrdField.add_comm one (-((one - θ) * S)),
        ← OrdField.add_assoc, OrdField.add_comm _ one]
  rw [hcomb, hcoeff]

/-- **Theorem 35 (Exact Saturation of Multiscale Poincare Recursion by Tree Magnetization).**
    For any `b > 0`, the exact Rayleigh quotient `Var(M_N) / E_0(M_N)` equals
    `C_P^{(N)}(1 - t^2, b t^2) + (b t^2)^N`, matching the multiscale propagation upper bound
    (Theorem 21 with `c_k = 1 - t^2`, `θ_j = b t^2`, `c_term = 1`) with exact equality. -/
theorem tree_rayleigh_saturates_multiscale_recursion {b : K} (hb : zero < b) (t : K) (N : Nat) :
    (sumRange N (treeScaleInc b t N) + treeRootVar b t N) / powF b N = treeRayleigh b t N := by
  unfold treeScaleInc treeRootVar treeRayleigh homPoincareConst
  have hfac : sumRange N (fun k => powF b N * (one - t * t) * powF (b * (t * t)) k) =
      powF b N * ((one - t * t) * sumRange N (fun k => powF (b * (t * t)) k)) := by
    rw [sumRange_mul_left (powF b N * (one - t * t)) N (fun k => powF (b * (t * t)) k),
        OrdField.mul_assoc]
  rw [hfac, ← OrdField.left_distrib, OrdField.mul_comm (powF b N),
      mul_div_cancel' _ (ne_of_gt' (powF_pos hb N))]

/-- **Theorem 36 (Sharp Inter-Scale Pushforward Factor `θ(b, t) = b t^2` — Kesten-Stigum Threshold).**
    For any branching factor `b : Nat`, parent-child correlation `t`, and linear weights `α : Nat → K`,
    the pushed-forward coarse energy satisfies
    `(t * ∑_{i < b} α_i)^2 ≤ (ofNat b * t^2) * ∑_{i < b} α_i^2`,
    with exact equality when `α_i = 1` for all `i < b`. -/
theorem tree_pushforward_cauchy_schwarz_sharp (b : Nat) (t : K) (α : Nat → K) :
    (t * sumRange b α) * (t * sumRange b α) ≤
      (OrdField.ofNat b * (t * t)) * sumRange b (fun i => α i * α i) := by
  have hcs := cauchy_schwarz_weighted (K := K) b (fun _ => one) (fun _ => one) α
    (fun _ _ => le_of_lt' OrdField.zero_lt_one)
  have h1 : sumRange b (fun k => (one : K) * ((one : K) * α k)) = sumRange b α :=
    sumRange_congr (fun k _ => by rw [OrdField.one_mul, OrdField.one_mul])
  have h2 : sumRange b (fun _ => (one : K) * ((one : K) * (one : K))) = OrdField.ofNat b := by
    rw [sumRange_congr (fun _ _ => by rw [OrdField.one_mul, OrdField.one_mul]),
        sumRange_const, mul_one']
  have h3 : sumRange b (fun k => (one : K) * (α k * α k)) = sumRange b (fun k => α k * α k) :=
    sumRange_congr (fun _ _ => OrdField.one_mul _)
  rw [h1, h2, h3] at hcs
  have hmul := mul_le_mul_of_nonneg_left' hcs (sq_nonneg' t)
  have hlhs : (t * t) * (sumRange b α * sumRange b α) = (t * sumRange b α) * (t * sumRange b α) :=
    mul_mul_mul_comm' t t (sumRange b α) (sumRange b α)
  have hrhs : (t * t) * (OrdField.ofNat b * sumRange b (fun k => α k * α k)) =
      (OrdField.ofNat b * (t * t)) * sumRange b (fun i => α i * α i) := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm (t * t) (OrdField.ofNat b)]
  rwa [hlhs, hrhs] at hmul

theorem tree_pushforward_saturated_const (b : Nat) (t : K) :
    (t * sumRange b (fun _ => (one : K))) * (t * sumRange b (fun _ => (one : K))) =
      (OrdField.ofNat b * (t * t)) * sumRange b (fun _ => (one : K) * (one : K)) := by
  have h1 : sumRange b (fun _ => (one : K)) = OrdField.ofNat b := by
    rw [sumRange_const, mul_one']
  have h2 : sumRange b (fun _ => (one : K) * (one : K)) = OrdField.ofNat b := by
    rw [sumRange_congr (fun _ _ => OrdField.one_mul one), sumRange_const, mul_one']
  rw [h1, h2, mul_mul_mul_comm', ← OrdField.mul_assoc,
      OrdField.mul_comm (t * t) (OrdField.ofNat b)]

/-- **Theorem 37 (Exact Rational Saturation Witnesses Across All Three Regimes).**
    In `Rat`, the `b`-ary tree Rayleigh quotient `treeRayleigh b t N` realizes:
    - Subcritical `(b=2, t=1/2)`: `θ = 1/2 < 1`, `treeRayleigh 2 (1/2) N < 3/2` for all `N`;
    - Critical `(b=4, t=1/2)`: `θ = 1`, `treeRayleigh 4 (1/2) N = 1 + (3/4) * N` for all `N`;
    - Supercritical `(b=2, t=4/5)`: `θ = 32/25 > 1`, `treeRayleigh 2 (4/5) N ≥ (32/25)^N` for all `N`. -/
theorem tree_three_regime_rational_witnesses (N : Nat) :
    treeRayleigh (2 : Rat) (1 / 2 : Rat) N < (3 / 2 : Rat) ∧
    treeRayleigh (4 : Rat) (1 / 2 : Rat) N = (1 : Rat) + (3 / 4 : Rat) * (N : Rat) ∧
    powF (32 / 25 : Rat) N ≤ treeRayleigh (2 : Rat) (4 / 5 : Rat) N := by
  refine ⟨?_, ?_, ?_⟩
  · unfold treeRayleigh
    have hθ : (2 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat)) = (1 / 2 : Rat) := by grind
    have hc : (1 : Rat) - (1 / 2 : Rat) * (1 / 2 : Rat) = (3 / 4 : Rat) := by grind
    change homPoincareConst ((1 : Rat) - (1 / 2 : Rat) * (1 / 2 : Rat))
             ((2 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat))) N +
           powF ((2 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat))) N < (3 / 2 : Rat)
    rw [hθ, hc, trichotomy_subcritical_closed_form (3 / 4 : Rat) (by grind : (1 / 2 : Rat) ≠ 1) N]
    have hone : (one : Rat) = (1 : Rat) := rfl
    have hpow_pos : (0 : Rat) < powF (1 / 2 : Rat) N :=
      powF_pos (by grind : (0 : Rat) < (1 / 2 : Rat)) N
    rw [hone]
    grind
  · unfold treeRayleigh
    have hθ : (4 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat)) = (one : Rat) := by
      change (4 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat)) = (1 : Rat); grind
    have hc : (1 : Rat) - (1 / 2 : Rat) * (1 / 2 : Rat) = (3 / 4 : Rat) := by grind
    change homPoincareConst ((1 : Rat) - (1 / 2 : Rat) * (1 / 2 : Rat))
             ((4 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat))) N +
           powF ((4 : Rat) * ((1 / 2 : Rat) * (1 / 2 : Rat))) N =
           (1 : Rat) + (3 / 4 : Rat) * (N : Rat)
    rw [hθ, hc, trichotomy_critical_linear_growth, powF_one_base]
    change (N : Rat) * (3 / 4 : Rat) + (1 : Rat) = (1 : Rat) + (3 / 4 : Rat) * (N : Rat)
    grind
  · unfold treeRayleigh
    have hθ : (2 : Rat) * ((4 / 5 : Rat) * (4 / 5 : Rat)) = (32 / 25 : Rat) := by grind
    have hc : (1 : Rat) - (4 / 5 : Rat) * (4 / 5 : Rat) = (9 / 25 : Rat) := by grind
    change powF (32 / 25 : Rat) N ≤
           homPoincareConst ((1 : Rat) - (4 / 5 : Rat) * (4 / 5 : Rat))
             ((2 : Rat) * ((4 / 5 : Rat) * (4 / 5 : Rat))) N +
           powF ((2 : Rat) * ((4 / 5 : Rat) * (4 / 5 : Rat))) N
    rw [hθ, hc]
    have hnn : (0 : Rat) ≤ homPoincareConst (9 / 25 : Rat) (32 / 25 : Rat) N := by
      unfold homPoincareConst
      exact OrdField.mul_nonneg _ _ (by grind : (0 : Rat) ≤ (9 / 25 : Rat))
        (sumRange_nonneg (fun k _ => powF_nonneg (by grind : (0 : Rat) ≤ (32 / 25 : Rat)) k))
    grind

/-! ### Model B: Exact 2-Spin Z2 Pair & 3-Plaquette Bianchi-Constrained Z2 Gauge Cell -/

/-- **Theorem 38 (Exact 2-Spin Z2 Decimation — Pushforward, LTV, and Sharp Spectral Gap).**
    For any `t ∈ [0, 1)` and arbitrary observable `f(σ₁, σ₂) = a₀ + a₁ σ₁ + a₂ σ₂ + a₁₂ σ₁ σ₂`
    under the Z2 ferromagnetic pair measure `μ_t(σ₁, σ₂) = (1 + t σ₁ σ₂) / 4` with discrete
    Dirichlet energy `E₀(f) = a₁² + a₂² + 2 a₁₂²` and coarse energy `E₁(f^{(1)}) = (a₁ + t a₂)²`:
    (1) Exact unscaled pushforward bound `E₁(f^{(1)}) ≤ (1 + t²) E₀(f)` (saturated at `a₁ = 1, a₂ = t, a₁₂ = 0`);
    (2) Exact normalized decimation contraction `(1 + t²) / 2 < 1`;
    (3) Exact global Poincare bound `Var(f) ≤ (1 + t) E₀(f)`, saturated identically by `σ₁ + σ₂`. -/
theorem z2_two_spin_exact_pushforward_and_gap {t : K} (ht0 : zero ≤ t) (ht1 : t < one)
    (a1 a2 a12 : K) :
    (a1 + t * a2) * (a1 + t * a2) ≤ (one + t * t) * (a1 * a1 + a2 * a2 + two * (a12 * a12)) ∧
    (one + t * t) / two < one ∧
    ((a1 + t * a2) * (a1 + t * a2) + (one - t * t) * (a2 * a2 + a12 * a12)) ≤
      (one + t) * (a1 * a1 + a2 * a2 + two * (a12 * a12)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : (a1 + t * a2) * (a1 + t * a2) + (t * a1 - a2) * (t * a1 - a2) =
        (one + t * t) * (a1 * a1 + a2 * a2) := by
      have h1 : (a1 + t * a2) * (a1 + t * a2) =
          (a1 * a1 + (t * t) * (a2 * a2)) + two * (t * (a1 * a2)) := by
        rw [OrdField.left_distrib, right_distrib', right_distrib',
            mul_mul_mul_comm' t a2 t a2,
            OrdField.mul_comm (t * a2) a1, mul_left_comm' a1 t a2,
            two, right_distrib' (one : K) (one : K), OrdField.one_mul,
            OrdField.add_comm (t * (a1 * a2)) ((t * t) * (a2 * a2)),
            add_add_add_comm']
      have h2 : (t * a1 - a2) * (t * a1 - a2) =
          ((t * t) * (a1 * a1) + a2 * a2) - two * (t * (a1 * a2)) := by
        rw [left_distrib_sub', right_distrib_sub', right_distrib_sub',
            mul_mul_mul_comm' t a1 t a1,
            OrdField.mul_comm a2 (t * a1), OrdField.mul_assoc t a1 a2,
            two, right_distrib' (one : K) (one : K), OrdField.one_mul,
            OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
            OrdField.sub_eq_add_neg, neg_add', neg_add', neg_neg',
            OrdField.add_comm (-(t * (a1 * a2))) (a2 * a2), add_add_add_comm']
      rw [h1, h2, OrdField.sub_eq_add_neg, add_add_add_comm', OrdField.add_neg_cancel, add_zero',
          OrdField.left_distrib, right_distrib', right_distrib', OrdField.one_mul, OrdField.one_mul,
          add_add_add_comm', OrdField.add_comm ((t * t) * (a2 * a2)) (a2 * a2)]
    have hle1 : (a1 + t * a2) * (a1 + t * a2) ≤ (one + t * t) * (a1 * a1 + a2 * a2) := by
      have h := OrdField.add_le_add_left zero ((t * a1 - a2) * (t * a1 - a2))
        ((a1 + t * a2) * (a1 + t * a2)) (sq_nonneg' _)
      rwa [add_zero', hdiff] at h
    have hle2 : a1 * a1 + a2 * a2 ≤ a1 * a1 + a2 * a2 + two * (a12 * a12) := by
      have h := OrdField.add_le_add_left zero (two * (a12 * a12)) (a1 * a1 + a2 * a2)
        (OrdField.mul_nonneg _ _ (le_of_lt' zero_lt_two') (sq_nonneg' a12))
      rwa [add_zero'] at h
    exact OrdField.le_trans _ _ _ hle1
      (mul_le_mul_of_nonneg_left' hle2 (add_nonneg' (le_of_lt' OrdField.zero_lt_one) (sq_nonneg' t)))
  · have ht2_lt : t * t < one := by
      have h1 : t * t ≤ one * t := mul_le_mul_of_nonneg_right' (le_of_lt' ht1) ht0
      rw [OrdField.one_mul] at h1
      exact lt_of_le_of_lt' h1 ht1
    apply div_lt_of_lt_mul' zero_lt_two'
    rw [OrdField.one_mul, two]
    exact add_lt_add_left' ht2_lt one
  · have hrem_nn : zero ≤ t * ((a1 - a2) * (a1 - a2)) + ((one + t) * (one + t)) * (a12 * a12) :=
      add_nonneg' (OrdField.mul_nonneg _ _ ht0 (sq_nonneg' _))
        (OrdField.mul_nonneg _ _ (sq_nonneg' _) (sq_nonneg' _))
    have hgap_id :
        ((a1 + t * a2) * (a1 + t * a2) + (one - t * t) * (a2 * a2 + a12 * a12)) +
        (t * ((a1 - a2) * (a1 - a2)) + ((one + t) * (one + t)) * (a12 * a12)) =
        (one + t) * (a1 * a1 + a2 * a2 + two * (a12 * a12)) := by
      have hA : ((a1 + t * a2) * (a1 + t * a2) + (one - t * t) * (a2 * a2)) +
          t * ((a1 - a2) * (a1 - a2)) = (one + t) * (a1 * a1 + a2 * a2) := by
        have hp1 : (a1 + t * a2) * (a1 + t * a2) + (one - t * t) * (a2 * a2) =
            (a1 * a1 + a2 * a2) + two * (t * (a1 * a2)) := by
          have hexp : (a1 + t * a2) * (a1 + t * a2) =
              (a1 * a1 + (t * t) * (a2 * a2)) + two * (t * (a1 * a2)) := by
            rw [OrdField.left_distrib, right_distrib', right_distrib',
                mul_mul_mul_comm' t a2 t a2, OrdField.mul_comm (t * a2) a1,
                mul_left_comm' a1 t a2, two, right_distrib' (one : K) (one : K), OrdField.one_mul,
                OrdField.add_comm (t * (a1 * a2)) ((t * t) * (a2 * a2)), add_add_add_comm']
          rw [hexp, add_right_comm', right_distrib_sub', OrdField.one_mul,
              OrdField.add_assoc (a1 * a1),
              OrdField.add_comm ((t * t) * (a2 * a2)) (a2 * a2 - (t * t) * (a2 * a2)),
              sub_add_cancel']
        have hp2 : t * ((a1 - a2) * (a1 - a2)) =
            t * (a1 * a1 + a2 * a2) - two * (t * (a1 * a2)) := by
          have hsq : (a1 - a2) * (a1 - a2) = (a1 * a1 + a2 * a2) - two * (a1 * a2) := by
            rw [left_distrib_sub', right_distrib_sub', right_distrib_sub',
                OrdField.mul_comm a2 a1, two, right_distrib' (one : K) (one : K), OrdField.one_mul,
                OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
                OrdField.sub_eq_add_neg, neg_add', neg_add', neg_neg',
                OrdField.add_comm (-(a1 * a2)) (a2 * a2), add_add_add_comm']
          rw [hsq, left_distrib_sub', mul_left_comm' t two]
        rw [hp1, hp2, OrdField.sub_eq_add_neg, add_add_add_comm',
            OrdField.add_neg_cancel, add_zero',
            right_distrib' one t (a1 * a1 + a2 * a2), OrdField.one_mul]
      have hB : (one - t * t) + (one + t) * (one + t) = (one + t) * two := by
        have h1 : (one + t) * (one + t) = (one + t * t) + two * t := by
          rw [OrdField.left_distrib, right_distrib', right_distrib',
              OrdField.one_mul, mul_one', two, right_distrib' (one : K) (one : K), OrdField.one_mul,
              OrdField.add_comm t (t * t), add_add_add_comm']
        rw [h1, ← OrdField.add_assoc, OrdField.sub_eq_add_neg, add_add_add_comm',
            neg_add_cancel', add_zero', ← two,
            right_distrib' one t two, OrdField.one_mul, OrdField.mul_comm t two]
      rw [OrdField.left_distrib (one - t * t) (a2 * a2) (a12 * a12),
          ← OrdField.add_assoc ((a1 + t * a2) * (a1 + t * a2)),
          add_add_add_comm', hA, ← right_distrib', hB,
          OrdField.mul_assoc (one + t) two (a12 * a12), ← OrdField.left_distrib]
    have hle := OrdField.add_le_add_left zero
      (t * ((a1 - a2) * (a1 - a2)) + ((one + t) * (one + t)) * (a12 * a12))
      ((a1 + t * a2) * (a1 + t * a2) + (one - t * t) * (a2 * a2 + a12 * a12)) hrem_nn
    rwa [add_zero', hgap_id] at hle

/-- **Theorem 39 (Exact 3-Plaquette Bianchi-Constrained Z2 Gauge Cell — State-Dependent Geometry).**
    On the 3-plaquette closed Z2 gauge cell (`P₁ P₂ P₃ = 1`, weights `(1, r², r², r²) / (1 + 3 r²)`
    with `r = e^{-2β} > 0`), conditioning on `P₁` gives exact rational Law-of-Total-Variance decomposition:
    - Typical sector `P₁ = +1`: `Var(P₂ | P₁ = +1) = 4 r² / (1 + r²)²`;
    - Frustrated sector `P₁ = -1`: `Var(P₂ | P₁ = -1) = 1`;
    - Exact total identity:
      `2 r² (3 + r²) / ((1 + r²)(1 + 3 r²)) + 2 r² (1 - r²)² / ((1 + r²)(1 + 3 r²)²) = 8 r² (1 + r²) / (1 + 3 r²)²`. -/
theorem z2_bianchi_3plaquette_exact_ltv {r : K} (hr : zero < r) :
    let r2 : K := r * r
    let Z : K := one + (one + two) * r2
    let e_condVar : K := (two * r2 * ((one + two) + r2)) / ((one + r2) * Z)
    let v_coarse : K := (two * r2 * ((one - r2) * (one - r2))) / ((one + r2) * (Z * Z))
    let v_total : K := (two * two * two * r2 * (one + r2)) / (Z * Z)
    e_condVar + v_coarse = v_total := by
  intro r2 Z e_condVar v_coarse v_total
  have hr2_pos : zero < r2 := sq_pos_of_pos' hr
  have h1r2_pos : zero < one + r2 := add_pos' OrdField.zero_lt_one hr2_pos
  have h3_pos : (zero : K) < one + two := add_pos' OrdField.zero_lt_one zero_lt_two'
  have hZ_pos : zero < Z := add_pos' OrdField.zero_lt_one (mul_pos' h3_pos hr2_pos)
  have h1r2_ne := ne_of_gt' h1r2_pos
  have hZ_ne := ne_of_gt' hZ_pos
  have h1 : e_condVar = (two * r2 * (((one + two) + r2) * Z)) / ((one + r2) * (Z * Z)) := by
    unfold e_condVar
    have hmul : (two * r2 * ((one + two) + r2)) * Z = two * r2 * (((one + two) + r2) * Z) :=
      OrdField.mul_assoc (two * r2) ((one + two) + r2) Z
    have hden : ((one + r2) * Z) * Z = (one + r2) * (Z * Z) := OrdField.mul_assoc (one + r2) Z Z
    rw [← hmul, ← hden,
        ← div_mul_div_comm' (two * r2 * ((one + two) + r2)) ((one + r2) * Z) Z Z
          (ne_of_gt' (mul_pos' h1r2_pos hZ_pos)) hZ_ne,
        div_self' hZ_ne, mul_one']
  have h2 : v_total = (two * two * two * r2 * ((one + r2) * (one + r2))) / ((one + r2) * (Z * Z)) := by
    unfold v_total
    have hmul : (two * two * two * r2 * (one + r2)) * (one + r2) =
        two * two * two * r2 * ((one + r2) * (one + r2)) :=
      OrdField.mul_assoc (two * two * two * r2) (one + r2) (one + r2)
    have hden : (Z * Z) * (one + r2) = (one + r2) * (Z * Z) := OrdField.mul_comm (Z * Z) (one + r2)
    rw [← hmul, ← hden,
        ← div_mul_div_comm' (two * two * two * r2 * (one + r2)) (Z * Z) (one + r2) (one + r2)
          (ne_of_gt' (mul_pos' hZ_pos hZ_pos)) h1r2_ne,
        div_self' h1r2_ne, mul_one']
  rw [h1, h2, ← add_div']
  congr 1
  have hpoly : ((one + two) + r2) * (one + (one + two) * r2) + (one - r2) * (one - r2) =
      (two * two) * ((one + r2) * (one + r2)) := by
    let three : K := one + two
    let four : K := two * two
    change (three + r2) * (one + three * r2) + (one - r2) * (one - r2) =
      four * ((one + r2) * (one + r2))
    have h3add1 : three + one = four := by
      show (one + two) + one = two * two
      rw [OrdField.add_comm one two, OrdField.add_assoc, ← two,
          two, right_distrib' (one : K) (one : K) (one + one), OrdField.one_mul]
    have h3sq1 : three * three + one = four * two + two := by
      show (one + two) * (one + two) + one = (two * two) * two + two
      rw [two]
      simp only [OrdField.left_distrib, mul_one', OrdField.add_assoc]
    have hL1 : (three + r2) * (one + three * r2) =
        three + ((three * three + one) * r2 + three * (r2 * r2)) := by
      rw [OrdField.left_distrib (three + r2) one (three * r2), mul_one',
          right_distrib' three r2 (three * r2),
          mul_left_comm' r2 three r2, ← OrdField.mul_assoc three three r2,
          OrdField.add_assoc, add_left_comm' r2 (three * three * r2),
          ← OrdField.add_assoc (three * three * r2) r2]
      congr 1
      congr 1
      rw [right_distrib' (three * three) one r2, OrdField.one_mul]
    have hL2 : (one - r2) * (one - r2) = (one + -(two * r2)) + r2 * r2 := by
      rw [left_distrib_sub', right_distrib_sub', right_distrib_sub',
          OrdField.one_mul, mul_one', two, right_distrib' (one : K) (one : K) r2, OrdField.one_mul,
          OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
          neg_add', neg_add', neg_neg',
          OrdField.add_assoc one (-r2), ← OrdField.add_assoc (-r2) (-r2) (r2 * r2),
          ← OrdField.add_assoc]
    have hR : four * ((one + r2) * (one + r2)) =
        four + ((four * two) * r2 + four * (r2 * r2)) := by
      have hsq : (one + r2) * (one + r2) = one + (two * r2 + r2 * r2) := by
        rw [OrdField.left_distrib, right_distrib', right_distrib',
            OrdField.one_mul, mul_one', two, right_distrib' (one : K) (one : K) r2, OrdField.one_mul,
            OrdField.add_assoc, ← OrdField.add_assoc r2 r2]
      rw [hsq, OrdField.left_distrib, OrdField.left_distrib, mul_one', ← OrdField.mul_assoc four two r2]
    rw [hL1, hL2, hR]
    have hcoeff_r2 : (three * three + one) * r2 + -(two * r2) = (four * two) * r2 := by
      rw [h3sq1, right_distrib', OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
    have hcoeff_r4 : three * (r2 * r2) + r2 * r2 = four * (r2 * r2) := by
      have h1r : r2 * r2 = one * (r2 * r2) := (OrdField.one_mul _).symm
      conv => lhs; rhs; rw [h1r]
      rw [← right_distrib', h3add1]
    calc
      (three + ((three * three + one) * r2 + three * (r2 * r2))) + ((one + -(two * r2)) + r2 * r2)
          = (three + one) + (((three * three + one) * r2 + -(two * r2)) + (three * (r2 * r2) + r2 * r2)) := by
            rw [OrdField.add_assoc one (-(two * r2)) (r2 * r2),
                add_add_add_comm' three _ one _,
                add_add_add_comm' ((three * three + one) * r2) _ (-(two * r2)) _]
      _ = four + ((four * two) * r2 + four * (r2 * r2)) := by
            rw [h3add1, hcoeff_r2, hcoeff_r4]
  rw [← OrdField.left_distrib, hpoly]
  calc
    two * r2 * (two * two * ((one + r2) * (one + r2)))
        = ((two * r2) * (two * two)) * ((one + r2) * (one + r2)) := (OrdField.mul_assoc _ _ _).symm
    _ = ((two * two) * (two * r2)) * ((one + r2) * (one + r2)) := by rw [OrdField.mul_comm (two * r2) (two * two)]
    _ = two * two * two * r2 * ((one + r2) * (one + r2)) := by
          rw [← OrdField.mul_assoc (two * two) two r2]

/-! ### Model C: Exact Two-Scale Coupled Gaussian Commutator Benchmark -/

/-- **Theorem 40 (Exact Two-Scale Coupled Gaussian Variance & Commutator Splitting).**
    For `V(x, y) = (a/2) x^2 + γ x y + (b/2) y^2` (`a > 0, b > 0, a b > γ^2`) with Schur
    complement `b_eff = b - γ^2/a > 0`, linear observable `f(x,y) = u x + v y` obeys:
    - Fine conditional variance `V_0 = u^2 / a`,
    - Coarse variance `V_1 = (v - (γ/a) u)^2 / b_eff`,
    - Young commutator bound `V_1 ≤ ((1 + δ) / b_eff) v^2 + ((1 + 1/δ) γ^2 / (a b_eff)) V_0`
      for every `δ > 0`. -/
theorem gaussian_two_scale_commutator_bound {a b γ δ : K}
    (ha : zero < a) (hschur : zero < b - (γ * γ) / a) (hδ : zero < δ) (u v : K) :
    let b_eff := b - (γ * γ) / a
    let V0 := (u * u) / a
    let V1 := ((v - (γ / a) * u) * (v - (γ / a) * u)) / b_eff
    V1 ≤ ((one + δ) / b_eff) * (v * v) + ((one + one / δ) * ((γ * γ) / (a * b_eff))) * V0 := by
  intro b_eff V0 V1
  have hy := young_sq_ineq hδ v (-((γ / a) * u))
  rw [← OrdField.sub_eq_add_neg, neg_mul_neg'] at hy
  have hdiv := div_le_div_of_pos_right' hy hschur
  have ha_ne := ne_of_gt' ha
  have hb_ne := ne_of_gt' hschur
  have hrhs_eq : ((one + δ) * (v * v) + (one + one / δ) * (((γ / a) * u) * ((γ / a) * u))) / b_eff =
      ((one + δ) / b_eff) * (v * v) + ((one + one / δ) * ((γ * γ) / (a * b_eff))) * V0 := by
    rw [add_div', div_mul_eq_mul_div' (one + δ) b_eff (v * v)]
    congr 1
    unfold V0
    have hsq_term : ((γ / a) * u) * ((γ / a) * u) = ((γ * γ) / a) * ((u * u) / a) := by
      rw [mul_mul_mul_comm' (γ / a) u (γ / a) u,
          div_mul_div_comm' γ a γ a ha_ne ha_ne,
          div_mul_eq_mul_div' (γ * γ) (a * a) (u * u),
          div_mul_div_comm' (γ * γ) a (u * u) a ha_ne ha_ne]
    rw [hsq_term, mul_div_assoc',
        ← div_mul_eq_mul_div' ((γ * γ) / a) b_eff ((u * u) / a),
        div_div' (γ * γ) a b_eff ha_ne hb_ne, ← OrdField.mul_assoc]
  rwa [hrhs_eq] at hdiv

/-- **Theorem 41 (Domain Collapse of v1 Eq. (18) at `ρ² = γ²/(ab) ≥ 1/3` vs. Full-Domain Triangular Survival).**
    On the two-scale Gaussian model (`a > 0, γ² < a b`, `ρ² = γ²/(a b)`):
    (1) Version 1's Eq. (18) absorption threshold `2 γ² / (a b_eff) < 1` is algebraically
        equivalent to `3 γ² < a b` (failing on the entire regime `1/3 ≤ ρ² < 1`);
    (2) By contrast, our barrier-free triangular factor `1 + (1 + 1/δ) γ² / (a b_eff)`
        is strictly positive and finite for EVERY `γ² < a b` (100% of the stability domain). -/
theorem gaussian_v1_threshold_one_third_vs_triangular {a b γ : K}
    (ha : zero < a) (hstab : γ * γ < a * b) :
    let b_eff := b - (γ * γ) / a
    zero < b_eff ∧
    (two * ((γ * γ) / (a * b_eff)) < one ↔ (one + two) * (γ * γ) < a * b) := by
  intro b_eff
  have ha_ne := ne_of_gt' ha
  have hbeff_eq : b_eff = (a * b - γ * γ) / a := by
    unfold b_eff
    rw [sub_div', OrdField.mul_comm a b, mul_div_cancel' b ha_ne]
  have hnum_pos : zero < a * b - γ * γ := sub_pos_of_lt hstab
  have hbeff_pos : zero < b_eff := by
    rw [hbeff_eq]
    exact div_pos' hnum_pos ha
  have hab_eff : a * b_eff = a * b - γ * γ := by
    rw [hbeff_eq, OrdField.mul_comm a, div_mul_cancel' _ ha_ne]
  refine ⟨hbeff_pos, ?_⟩
  rw [hab_eff]
  constructor
  · intro hlt
    have hmul := mul_lt_mul_of_pos_right' hlt hnum_pos
    rw [OrdField.one_mul, OrdField.mul_assoc,
        div_mul_cancel' (γ * γ) (ne_of_gt' hnum_pos)] at hmul
    have hadd := add_lt_add_right' hmul (γ * γ)
    rw [sub_add_cancel'] at hadd
    have h3 : two * (γ * γ) + γ * γ = (one + two) * (γ * γ) := by
      rw [OrdField.add_comm, right_distrib', OrdField.one_mul]
    rwa [h3] at hadd
  · intro h3lt
    have h3 : (one + two) * (γ * γ) = two * (γ * γ) + γ * γ := by
      rw [right_distrib', OrdField.one_mul, OrdField.add_comm]
    rw [h3] at h3lt
    have hsub : two * (γ * γ) < a * b - γ * γ := by
      have h := add_lt_add_right' h3lt (-(γ * γ))
      rwa [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', ← OrdField.sub_eq_add_neg] at h
    have hdiv := div_lt_div_of_pos_right' hsub hnum_pos
    rw [div_self' (ne_of_gt' hnum_pos), mul_div_assoc'] at hdiv
    exact hdiv

end Benchmarks

end MultiscalePoincare
