/-
  MartingaleVarianceCore.lean
  Concrete finite probability spaces, nested partition filtrations,
  first-principles proofs of the Tower Property, Martingale Difference
  Orthogonality, exact N-scale Law of Total Variance telescoping,
  fine-scale tail identity, and block-averaging adjoint scaling budgets
  for ARR-2026-6RKVSY9K529RTVRV (v2).
-/

import OrderedFieldCore

namespace MultiscalePoincare

section ConcreteMartingale

variable {K : Type} [OrdField K]

/-- A concrete finite probability space on `{0, ..., size - 1}` over any `OrdField K`. -/
structure FinProbSpace (K : Type) [OrdField K] where
  size : Nat
  w : Nat → K
  w_nonneg : ∀ i, i < size → zero ≤ w i
  sum_w : sumRange size w = one

/-- Expectation `E_μ[f] = ∑_{i < size} w(i) f(i)`. -/
def expect (μ : FinProbSpace K) (f : Nat → K) : K :=
  sumRange μ.size (fun i => μ.w i * f i)

/-- Variance `Var_μ(f) = E_μ[(f - E_μ[f])^2]`. -/
def var (μ : FinProbSpace K) (f : Nat → K) : K :=
  expect μ (fun i => (f i - expect μ f) * (f i - expect μ f))

/-- Covariance `Cov_μ(f, g) = E_μ[(f - E_μ[f])(g - E_μ[g])]`. -/
def cov (μ : FinProbSpace K) (f g : Nat → K) : K :=
  expect μ (fun i => (f i - expect μ f) * (g i - expect μ g))

theorem expect_congr (μ : FinProbSpace K) {f g : Nat → K}
    (h : ∀ i, i < μ.size → f i = g i) : expect μ f = expect μ g :=
  sumRange_congr (fun i hi => by rw [h i hi])

theorem expect_add (μ : FinProbSpace K) (f g : Nat → K) :
    expect μ (fun i => f i + g i) = expect μ f + expect μ g := by
  unfold expect
  rw [← sumRange_add]
  exact sumRange_congr (fun i _ => OrdField.left_distrib (μ.w i) (f i) (g i))

theorem expect_sub (μ : FinProbSpace K) (f g : Nat → K) :
    expect μ (fun i => f i - g i) = expect μ f - expect μ g := by
  unfold expect
  rw [← sumRange_sub]
  exact sumRange_congr (fun i _ => left_distrib_sub' (μ.w i) (f i) (g i))

theorem expect_mul_left (μ : FinProbSpace K) (c : K) (f : Nat → K) :
    expect μ (fun i => c * f i) = c * expect μ f := by
  unfold expect
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun i _ => mul_left_comm' (μ.w i) c (f i))

theorem expect_const (μ : FinProbSpace K) (c : K) :
    expect μ (fun _ => c) = c := by
  unfold expect
  rw [sumRange_mul_right, μ.sum_w, OrdField.one_mul]

theorem expect_nonneg (μ : FinProbSpace K) {f : Nat → K}
    (hf : ∀ i, i < μ.size → zero ≤ f i) : zero ≤ expect μ f :=
  sumRange_nonneg (fun i hi => OrdField.mul_nonneg _ _ (μ.w_nonneg i hi) (hf i hi))

theorem expect_le_expect (μ : FinProbSpace K) {f g : Nat → K}
    (hfg : ∀ i, i < μ.size → f i ≤ g i) : expect μ f ≤ expect μ g :=
  sumRange_le_sumRange (fun i hi => mul_le_mul_of_nonneg_left' (hfg i hi) (μ.w_nonneg i hi))

theorem var_nonneg (μ : FinProbSpace K) (f : Nat → K) : zero ≤ var μ f :=
  expect_nonneg μ (fun i _ => sq_nonneg' (f i - expect μ f))

theorem var_congr (μ : FinProbSpace K) {f g : Nat → K}
    (h : ∀ i, i < μ.size → f i = g i) : var μ f = var μ g := by
  unfold var
  have he : expect μ f = expect μ g := expect_congr μ h
  rw [he]
  exact expect_congr μ (fun i hi => by rw [h i hi])

/-- **Theorem 10 (Second-Moment Variance Identity).**
    `Var_μ(f) = E_μ[f^2] - (E_μ[f])^2`. -/
theorem var_eq_second_moment_sub_sq (μ : FinProbSpace K) (f : Nat → K) :
    var μ f = expect μ (fun i => f i * f i) - expect μ f * expect μ f := by
  unfold var
  let m := expect μ f
  have hexp : ∀ i, (f i - m) * (f i - m) = (f i * f i - (two : K) * (m * f i)) + m * m := by
    intro i
    rw [left_distrib_sub', right_distrib_sub', right_distrib_sub',
        OrdField.mul_comm (f i) m, two, right_distrib' (one : K) (one : K), OrdField.one_mul,
        OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
        OrdField.sub_eq_add_neg, neg_add', neg_add', neg_neg',
        OrdField.add_assoc, ← OrdField.add_assoc (-(m * f i)) (-(m * f i)), ← OrdField.add_assoc]
  change expect μ (fun i => (f i - m) * (f i - m)) = expect μ (fun i => f i * f i) - m * m
  rw [expect_congr μ (fun i _ => hexp i), expect_add, expect_sub,
      expect_mul_left, expect_mul_left, expect_const]
  rw [two, right_distrib' (one : K) (one : K), OrdField.one_mul,
      OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, neg_add',
      OrdField.add_assoc, OrdField.add_assoc, neg_add_cancel', add_zero']

/-- **Theorem 11 (Covariance Cauchy-Schwarz Inequality).**
    `Cov_μ(f, g)^2 ≤ Var_μ(f) * Var_μ(g)`. -/
theorem cov_sq_le_var_mul_var (μ : FinProbSpace K) (f g : Nat → K) :
    cov μ f g * cov μ f g ≤ var μ f * var μ g := by
  unfold cov var expect
  exact cauchy_schwarz_weighted μ.size μ.w
    (fun i => f i - sumRange μ.size (fun j => μ.w j * f j))
    (fun i => g i - sumRange μ.size (fun j => μ.w j * g j))
    μ.w_nonneg

/-- A concrete finite coarse partition (σ-algebra) of `μ` into `numBlocks` blocks of positive mass. -/
structure CoarseMap (μ : FinProbSpace K) where
  numBlocks : Nat
  block : Nat → Nat
  block_lt : ∀ i, i < μ.size → block i < numBlocks
  blockMass_pos : ∀ b, b < numBlocks →
    zero < sumRange μ.size (fun i => if block i = b then μ.w i else zero)

/-- Mass `μ(B_b)` of coarse block `b`. -/
def CoarseMap.blockMass {μ : FinProbSpace K} (C : CoarseMap μ) (b : Nat) : K :=
  sumRange μ.size (fun i => if C.block i = b then μ.w i else zero)

theorem CoarseMap.blockMass_pos' {μ : FinProbSpace K} (C : CoarseMap μ) (b : Nat) (hb : b < C.numBlocks) :
    zero < C.blockMass b := C.blockMass_pos b hb

/-- Block-weighted sum `∑_{i ∈ B_b} w(i) f(i)`. -/
def CoarseMap.blockWeightedSum {μ : FinProbSpace K} (C : CoarseMap μ) (b : Nat) (f : Nat → K) : K :=
  sumRange μ.size (fun i => if C.block i = b then μ.w i * f i else zero)

/-- Conditional expectation value `E[f | B_b]` on block `b`. -/
def CoarseMap.condExpBlock {μ : FinProbSpace K} (C : CoarseMap μ) (b : Nat) (f : Nat → K) : K :=
  C.blockWeightedSum b f / C.blockMass b

/-- Conditional expectation random variable `E[f | G](i) = E[f | B_{block(i)}]`. -/
def CoarseMap.condExp {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) (i : Nat) : K :=
  C.condExpBlock (C.block i) f

/-- Conditional variance value `Var(f | B_b)` on block `b`. -/
def CoarseMap.condVarBlock {μ : FinProbSpace K} (C : CoarseMap μ) (b : Nat) (f : Nat → K) : K :=
  C.blockWeightedSum b (fun j => (f j - C.condExpBlock b f) * (f j - C.condExpBlock b f)) / C.blockMass b

/-- Conditional variance random variable `Var(f | G)(i) = Var(f | B_{block(i)})`. -/
def CoarseMap.condVar {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) (i : Nat) : K :=
  C.condVarBlock (C.block i) f

private theorem sumRange_indicator_single (B : Nat) (b : Nat) (hb : b < B) (v : K) :
    sumRange B (fun c => if b = c then v else zero) = v := by
  induction B with
  | zero => exact False.elim (Nat.not_lt_zero b hb)
  | succ m ih =>
    rw [sumRange_succ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | heq
    · have hne : b ≠ m := Nat.ne_of_lt hlt
      simp only [hne, ite_false]
      rw [add_zero', ih hlt]
    · subst heq
      simp only [ite_true]
      have hzero : sumRange b (fun c => if b = c then v else zero) = zero := by
        have h := sumRange_congr (n := b) (f := fun c => if b = c then v else zero) (g := fun _ => zero)
          (fun c hc => by have hne : b ≠ c := Nat.ne_of_gt hc; simp [hne])
        rw [h, sumRange_const, mul_zero']
      rw [hzero, OrdField.zero_add]

/-- Partition-of-unity sum decomposition: summing over all states equals summing by blocks. -/
theorem CoarseMap.expect_eq_sum_blocks {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    expect μ f = sumRange C.numBlocks (fun b => C.blockWeightedSum b f) := by
  unfold expect CoarseMap.blockWeightedSum
  rw [sumRange_swap]
  apply sumRange_congr
  intro i hi
  symm
  exact sumRange_indicator_single C.numBlocks (C.block i) (C.block_lt i hi) (μ.w i * f i)

/-- Expectation of any block-measurable function `g(block i)`. -/
theorem CoarseMap.expect_block_measurable {μ : FinProbSpace K} (C : CoarseMap μ) (g : Nat → K) :
    expect μ (fun i => g (C.block i)) = sumRange C.numBlocks (fun b => C.blockMass b * g b) := by
  rw [C.expect_eq_sum_blocks]
  apply sumRange_congr
  intro b _
  unfold CoarseMap.blockWeightedSum CoarseMap.blockMass
  rw [← sumRange_mul_right]
  apply sumRange_congr
  intro i _
  by_cases h : C.block i = b
  · simp [h]
  · simp [h, zero_mul']

/-- **Theorem 12 (Exact Law of Iterated Expectations on Concrete Partitions).**
    `E_μ[E[f | G]] = E_μ[f]`. -/
theorem CoarseMap.expect_condExp {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    expect μ (C.condExp f) = expect μ f := by
  have hbm := C.expect_block_measurable (fun b => C.condExpBlock b f)
  change expect μ (fun i => C.condExpBlock (C.block i) f) = expect μ f
  rw [hbm, C.expect_eq_sum_blocks]
  apply sumRange_congr
  intro b hb
  unfold CoarseMap.condExpBlock
  rw [OrdField.mul_comm, div_mul_cancel' _ (ne_of_gt' (C.blockMass_pos' b hb))]

/-- **Theorem 13 (Exact L²-Orthogonality of Conditional Residuals).**
    For every block-measurable function `h(block i)`,
    `E_μ[(f - E[f | G]) * h(block ·)] = 0`. -/
theorem CoarseMap.condExp_orthogonal {μ : FinProbSpace K} (C : CoarseMap μ)
    (f : Nat → K) (h : Nat → K) :
    expect μ (fun i => (f i - C.condExp f i) * h (C.block i)) = zero := by
  rw [C.expect_eq_sum_blocks]
  have hzero : sumRange C.numBlocks (fun _ => (zero : K)) = zero := by
    rw [sumRange_const, mul_zero']
  rw [← hzero]
  apply sumRange_congr
  intro b hb
  have h1 : C.blockWeightedSum b (fun i => (f i - C.condExp f i) * h (C.block i)) =
      (C.blockWeightedSum b f - C.blockMass b * C.condExpBlock b f) * h b := by
    unfold CoarseMap.blockWeightedSum CoarseMap.blockMass CoarseMap.condExp
    rw [right_distrib_sub', ← sumRange_mul_right, ← sumRange_mul_right,
        ← sumRange_mul_right, ← sumRange_sub]
    apply sumRange_congr
    intro i _
    by_cases hbi : C.block i = b
    · simp only [hbi, ite_true]
      rw [right_distrib_sub', left_distrib_sub', ← OrdField.mul_assoc, ← OrdField.mul_assoc]
    · simp only [hbi, ite_false]
      rw [zero_mul', zero_mul', zero_mul', sub_self']
  rw [h1]
  unfold CoarseMap.condExpBlock
  rw [OrdField.mul_comm (C.blockMass b), div_mul_cancel' _ (ne_of_gt' (C.blockMass_pos' b hb)),
      sub_self', zero_mul']

/-- Exact block-sum formula for `E_μ[Var(f | G)] = E_μ[(f - E[f | G])^2]`. -/
theorem CoarseMap.expect_condVar_eq_residual_sq {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    expect μ (C.condVar f) = expect μ (fun i => (f i - C.condExp f i) * (f i - C.condExp f i)) := by
  have hbm := C.expect_block_measurable (fun b => C.condVarBlock b f)
  change expect μ (fun i => C.condVarBlock (C.block i) f) = _
  rw [hbm, C.expect_eq_sum_blocks]
  apply sumRange_congr
  intro b hb
  unfold CoarseMap.condVarBlock
  rw [OrdField.mul_comm, div_mul_cancel' _ (ne_of_gt' (C.blockMass_pos' b hb))]
  unfold CoarseMap.blockWeightedSum CoarseMap.condExp
  apply sumRange_congr
  intro i _
  by_cases hbi : C.block i = b
  · simp [hbi]
  · simp [hbi]

/-- **Theorem 14 (Exact Law of Total Variance — First-Principles Proof).**
    `Var_μ(f) = E_μ[Var(f | G)] + Var_μ(E[f | G])`. -/
theorem CoarseMap.law_of_total_variance {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    var μ f = expect μ (C.condVar f) + var μ (C.condExp f) := by
  rw [C.expect_condVar_eq_residual_sq]
  unfold var
  rw [C.expect_condExp]
  let m := expect μ f
  change expect μ (fun i => (f i - m) * (f i - m)) =
         expect μ (fun i => (f i - C.condExp f i) * (f i - C.condExp f i)) +
         expect μ (fun i => (C.condExp f i - m) * (C.condExp f i - m))
  have hdecomp : ∀ i,
      (f i - m) * (f i - m) =
      ((f i - C.condExp f i) * (f i - C.condExp f i) +
       (C.condExp f i - m) * (C.condExp f i - m)) +
      (two : K) * ((f i - C.condExp f i) * (C.condExp f i - m)) := by
    intro i
    have hsplit : f i - m = (f i - C.condExp f i) + (C.condExp f i - m) := by
      rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
          OrdField.add_assoc, ← OrdField.add_assoc (-(C.condExp f i)) (C.condExp f i),
          neg_add_cancel', OrdField.zero_add]
    rw [hsplit, OrdField.left_distrib, right_distrib', right_distrib',
        OrdField.mul_comm (C.condExp f i - m) (f i - C.condExp f i),
        two, right_distrib' (one : K) (one : K), OrdField.one_mul]
    rw [OrdField.add_comm ((f i - C.condExp f i) * (C.condExp f i - m))
          ((C.condExp f i - m) * (C.condExp f i - m)),
        add_add_add_comm']
  rw [expect_congr μ (fun i _ => hdecomp i), expect_add, expect_add, expect_mul_left]
  have horth : expect μ (fun i => (f i - C.condExp f i) * (C.condExp f i - m)) = zero :=
    C.condExp_orthogonal f (fun b => C.condExpBlock b f - m)
  rw [horth, mul_zero', add_zero']

theorem CoarseMap.expect_condVar_nonneg {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    zero ≤ expect μ (C.condVar f) := by
  rw [C.expect_condVar_eq_residual_sq]
  exact expect_nonneg μ (fun i _ => sq_nonneg' _)

theorem CoarseMap.expect_condVar_le_var {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    expect μ (C.condVar f) ≤ var μ f := by
  rw [C.law_of_total_variance]
  have h := OrdField.add_le_add_left zero (var μ (C.condExp f)) (expect μ (C.condVar f)) (var_nonneg μ _)
  rwa [add_zero'] at h

theorem CoarseMap.var_condExp_le_var {μ : FinProbSpace K} (C : CoarseMap μ) (f : Nat → K) :
    var μ (C.condExp f) ≤ var μ f := by
  have h := add_le_add_right' (C.expect_condVar_nonneg f) (var μ (C.condExp f))
  rw [OrdField.zero_add, ← C.law_of_total_variance f] at h
  exact h

/-- Coarsening relation: `C2` is coarser than `C1` when `C2.block` factors through `C1.block`. -/
structure Coarsens {μ : FinProbSpace K} (C1 C2 : CoarseMap μ) where
  proj : Nat → Nat
  proj_lt : ∀ b, b < C1.numBlocks → proj b < C2.numBlocks
  factor : ∀ i, i < μ.size → C2.block i = proj (C1.block i)

theorem Coarsens.blockWeightedSum_condExp {μ : FinProbSpace K} {C1 C2 : CoarseMap μ}
    (H : Coarsens C1 C2) (b2 : Nat) (f : Nat → K) :
    C2.blockWeightedSum b2 (C1.condExp f) = C2.blockWeightedSum b2 f := by
  have hsub : C2.blockWeightedSum b2 (C1.condExp f) - C2.blockWeightedSum b2 f = zero := by
    have hdiff : C2.blockWeightedSum b2 f - C2.blockWeightedSum b2 (C1.condExp f) =
        expect μ (fun i => (f i - C1.condExp f i) * (if H.proj (C1.block i) = b2 then one else zero)) := by
      unfold CoarseMap.blockWeightedSum expect
      rw [← sumRange_sub]
      apply sumRange_congr
      intro i hi
      rw [H.factor i hi]
      by_cases h : H.proj (C1.block i) = b2
      · simp only [h, ite_true]
        rw [mul_one', left_distrib_sub']
      · simp only [h, ite_false]
        rw [mul_zero', mul_zero', sub_self']
    have horth := C1.condExp_orthogonal f (fun b1 => if H.proj b1 = b2 then one else zero)
    rw [horth] at hdiff
    have hneg := congrArg (- ·) hdiff
    rw [neg_sub', neg_zero'] at hneg
    exact hneg
  have h := congrArg (· + C2.blockWeightedSum b2 f) hsub
  rwa [sub_add_cancel', OrdField.zero_add] at h

/-- **Theorem 15 (Exact Tower Property of Conditional Expectation).**
    If `C2` coarsens `C1`, then `E[E[f | G1] | G2] = E[f | G2]` pointwise. -/
theorem Coarsens.condExp_tower {μ : FinProbSpace K} {C1 C2 : CoarseMap μ}
    (H : Coarsens C1 C2) (f : Nat → K) (i : Nat) :
    C2.condExp (C1.condExp f) i = C2.condExp f i := by
  change C2.blockWeightedSum (C2.block i) (C1.condExp f) / C2.blockMass (C2.block i) =
         C2.blockWeightedSum (C2.block i) f / C2.blockMass (C2.block i)
  rw [H.blockWeightedSum_condExp]

/-- A concrete `N`-scale decreasing filtration `G_0 ⊃ G_1 ⊃ ... ⊃ G_N` on `μ`,
    starting at the discrete σ-algebra `G_0` (`E[f | G_0] = f` on the support). -/
structure FiniteFiltration (μ : FinProbSpace K) (N : Nat) where
  level : (k : Nat) → k ≤ N → CoarseMap μ
  step : ∀ (k : Nat) (hk : k < N), Coarsens (level k (Nat.le_of_lt hk)) (level (k + 1) hk)
  discrete_zero : ∀ f i, i < μ.size → (level 0 (Nat.zero_le N)).condExp f i = f i

/-- Scale-`k` conditional expectation `f^{(k)} = E[f | G_k]`. -/
def FiniteFiltration.fScale {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (k : Nat) (hk : k ≤ N) (f : Nat → K) : Nat → K :=
  (F.level k hk).condExp f

/-- Scale-`k` martingale difference `d_k = f^{(k)} - f^{(k+1)}`. -/
def FiniteFiltration.mDiff {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (k : Nat) (hk : k < N) (f : Nat → K) (i : Nat) : K :=
  F.fScale k (Nat.le_of_lt hk) f i - F.fScale (k + 1) hk f i

/-- Scale-`k` conditional variance increment `V_k = E_μ[Var(f^{(k)} | G_{k+1})]`. -/
def FiniteFiltration.scaleVarInc {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (f : Nat → K) (k : Nat) : K :=
  if hk : k < N then
    expect μ ((F.level (k + 1) hk).condVar (F.fScale k (Nat.le_of_lt hk) f))
  else
    zero

/-- Transitive coarsening along any two scales `j ≤ k ≤ N`. -/
def FiniteFiltration.coarsens_le {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) {j k : Nat} (hjk : j ≤ k) (hk : k ≤ N) :
    Coarsens (F.level j (Nat.le_trans hjk hk)) (F.level k hk) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    exact ⟨id, fun _ hb => hb, fun _ _ => rfl⟩
  | succ m ih =>
    by_cases heq : j = m + 1
    · subst heq
      exact ⟨id, fun _ hb => hb, fun _ _ => rfl⟩
    · have hjm : j ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hjk heq)
      let H1 := ih hjm (Nat.le_of_lt hk)
      let H2 := F.step m hk
      exact ⟨fun b => H2.proj (H1.proj b),
             fun b hb => H2.proj_lt _ (H1.proj_lt b hb),
             fun i hi => by rw [H2.factor i hi, H1.factor i hi]⟩

/-- **Theorem 16 (Martingale Difference Zero-Mean Property).**
    `E_μ[f^{(k)} - f^{(k+1)}] = 0` for every scale `k < N`. -/
theorem FiniteFiltration.mDiff_zero_mean {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (k : Nat) (hk : k < N) (f : Nat → K) :
    expect μ (F.mDiff k hk f) = zero := by
  unfold FiniteFiltration.mDiff FiniteFiltration.fScale
  rw [expect_sub, (F.level k (Nat.le_of_lt hk)).expect_condExp,
      (F.level (k + 1) hk).expect_condExp, sub_self']

/-- **Theorem 17 (Martingale Difference L²-Orthogonality Across Distinct Scales).**
    For any `j < k < N`, `E_μ[d_j * d_k] = 0`. -/
theorem FiniteFiltration.mDiff_orthogonal {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) {j k : Nat} (hjk : j < k) (hk : k < N) (f : Nat → K) :
    expect μ (fun i => F.mDiff j (Nat.lt_trans hjk hk) f i * F.mDiff k hk f i) = zero := by
  have hj1_le_k : j + 1 ≤ k := hjk
  let H_k : Coarsens (F.level (j + 1) (Nat.lt_trans hjk hk)) (F.level k (Nat.le_of_lt hk)) :=
    F.coarsens_le hj1_le_k (Nat.le_of_lt hk)
  let H_k1 : Coarsens (F.level (j + 1) (Nat.lt_trans hjk hk)) (F.level (k + 1) hk) :=
    F.coarsens_le (Nat.le_succ_of_le hj1_le_k) hk
  let hstep_j := F.step j (Nat.lt_trans hjk hk)
  have htower : ∀ i, F.fScale (j + 1) (Nat.lt_trans hjk hk) f i =
      (F.level (j + 1) (Nat.lt_trans hjk hk)).condExp (F.fScale j (Nat.le_of_lt (Nat.lt_trans hjk hk)) f) i := by
    intro i
    unfold FiniteFiltration.fScale
    exact (hstep_j.condExp_tower f i).symm
  have hmeas : ∀ i, i < μ.size →
      F.mDiff k hk f i =
      ((F.level k (Nat.le_of_lt hk)).condExpBlock (H_k.proj ((F.level (j + 1) (Nat.lt_trans hjk hk)).block i)) f -
       (F.level (k + 1) hk).condExpBlock (H_k1.proj ((F.level (j + 1) (Nat.lt_trans hjk hk)).block i)) f) := by
    intro i hi
    unfold FiniteFiltration.mDiff FiniteFiltration.fScale CoarseMap.condExp
    rw [H_k.factor i hi, H_k1.factor i hi]
  have hrew : expect μ (fun i => F.mDiff j (Nat.lt_trans hjk hk) f i * F.mDiff k hk f i) =
      expect μ (fun i =>
        (F.fScale j (Nat.le_of_lt (Nat.lt_trans hjk hk)) f i -
         (F.level (j + 1) (Nat.lt_trans hjk hk)).condExp (F.fScale j (Nat.le_of_lt (Nat.lt_trans hjk hk)) f) i) *
        ((F.level k (Nat.le_of_lt hk)).condExpBlock (H_k.proj ((F.level (j + 1) (Nat.lt_trans hjk hk)).block i)) f -
         (F.level (k + 1) hk).condExpBlock (H_k1.proj ((F.level (j + 1) (Nat.lt_trans hjk hk)).block i)) f)) := by
    apply expect_congr μ
    intro i hi
    rw [hmeas i hi]
    unfold FiniteFiltration.mDiff
    rw [htower i]
  rw [hrew]
  exact (F.level (j + 1) (Nat.lt_trans hjk hk)).condExp_orthogonal
    (F.fScale j (Nat.le_of_lt (Nat.lt_trans hjk hk)) f)
    (fun b => (F.level k (Nat.le_of_lt hk)).condExpBlock (H_k.proj b) f -
              (F.level (k + 1) hk).condExpBlock (H_k1.proj b) f)

/-- Exact partial telescoping identity from scale `0` to scale `m ≤ N`. -/
theorem FiniteFiltration.partial_variance_telescoping {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (f : Nat → K) :
    ∀ (m : Nat) (hm : m ≤ N),
      var μ f = sumRange m (F.scaleVarInc f) + var μ (F.fScale m hm f) := by
  intro m hm
  induction m with
  | zero =>
    rw [sumRange_zero, OrdField.zero_add]
    exact var_congr μ (fun i hi => (F.discrete_zero f i hi).symm)
  | succ k ih =>
    have hk : k < N := hm
    have hk_le : k ≤ N := Nat.le_of_lt hk
    have hprev := ih hk_le
    rw [sumRange_succ, OrdField.add_assoc, hprev]
    congr 1
    unfold FiniteFiltration.scaleVarInc
    simp only [hk, dite_true]
    have hltv := (F.level (k + 1) hk).law_of_total_variance (F.fScale k hk_le f)
    have htower : var μ ((F.level (k + 1) hk).condExp (F.fScale k hk_le f)) =
        var μ (F.fScale (k + 1) hk f) := by
      apply var_congr μ
      intro i _
      exact (F.step k hk).condExp_tower f i
    rw [htower] at hltv
    exact hltv

/-- **Theorem 18 (Exact N-Scale Law of Total Variance Telescoping).**
    `Var_μ(f) = ∑_{k=0}^{N-1} E_μ[Var(f^{(k)} | G_{k+1})] + Var_μ(f^{(N)})`. -/
theorem FiniteFiltration.multiscale_variance_telescoping {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (f : Nat → K) :
    var μ f = sumRange N (F.scaleVarInc f) + var μ (F.fScale N (Nat.le_refl N) f) :=
  F.partial_variance_telescoping f N (Nat.le_refl N)

/-- **Theorem 19 (Exact Fine-Scale Tail Variance Identity — Triangular Structure).**
    For every intermediate scale `m ≤ N`,
    `E_μ[Var(f | G_m)] = ∑_{k=0}^{m-1} E_μ[Var(f^{(k)} | G_{k+1})]`.
    This exact identity exposes the strictly lower-triangular dependence of fine-scale
    conditional variance that Version 1 discarded by crudely replacing `E[Var(f|G_m)]` with `Var_μ(f)`. -/
theorem FiniteFiltration.fine_scale_tail_variance_eq {μ : FinProbSpace K} {N : Nat}
    (F : FiniteFiltration μ N) (f : Nat → K) (m : Nat) (hm : m ≤ N) :
    expect μ ((F.level m hm).condVar f) = sumRange m (F.scaleVarInc f) := by
  have h1 := (F.level m hm).law_of_total_variance f
  have h2 := F.partial_variance_telescoping f m hm
  unfold FiniteFiltration.fScale at h2
  have heq : expect μ ((F.level m hm).condVar f) + var μ ((F.level m hm).condExp f) =
             sumRange m (F.scaleVarInc f) + var μ ((F.level m hm).condExp f) := by
    rw [← h1, h2]
  have h := congrArg (· + -(var μ ((F.level m hm).condExp f))) heq
  rw [OrdField.add_assoc, OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', add_zero'] at h
  exact h

/-- **Theorem 20 (Block-Averaging Adjoint Scaling & Exact 4D Geometric Budgets).**
    For any per-step block-averaging contraction `r = 1 / n` with `n ≥ 2`,
    the cumulative commutator factor satisfies `∑_{k=0}^{N-1} r^k < n / (n - 1)` uniformly in `N`.
    In `d = 4`: transversal averaging (`n = 8`) yields `< 8/7`, and Balaban longitudinal-transversal
    averaging (`n = 4`) yields `< 4/3`. -/
theorem block_adjoint_geometric_budget (n : Nat) (hn : 2 ≤ n) (N : Nat) :
    sumRange N (fun k => powF (one / (OrdField.ofNat n : K)) k) <
      (OrdField.ofNat n : K) / ((OrdField.ofNat n : K) - one) := by
  let kn : K := OrdField.ofNat n
  have hn_pos : (zero : K) < kn := ofNat_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
  have h1_lt_n : (one : K) < kn := by
    cases n with
    | zero => contradiction
    | succ m =>
      cases m with
      | zero => contradiction
      | succ p =>
        show (one : K) < OrdField.ofNat (p + 2)
        rw [OrdField.ofNat_succ, OrdField.ofNat_succ]
        have hnn := ofNat_nonneg (K := K) p
        have h1 : (one : K) ≤ OrdField.ofNat p + one := by
          have h := add_le_add_right' hnn (one : K)
          rwa [OrdField.zero_add] at h
        exact lt_of_le_of_lt' h1 (by
          have h := add_lt_add_left' (OrdField.zero_lt_one (K := K)) (OrdField.ofNat p + one)
          rwa [add_zero'] at h)
  have hr_pos : (zero : K) < one / kn := inv_pos' hn_pos
  have hr_lt1 : one / kn < one := by
    apply div_lt_of_lt_mul' hn_pos
    rwa [OrdField.one_mul]
  have h1r_pos : zero < one - one / kn := sub_pos_of_lt hr_lt1
  have hr_ne1 : one / kn ≠ one := ne_of_lt' hr_lt1
  change sumRange N (fun k => powF (one / kn) k) < kn / (kn - one)
  rw [geom_sum_subcritical_eq hr_ne1 N]
  have hpow_pos : zero < powF (one / kn) N := powF_pos hr_pos N
  have hnum_lt : one - powF (one / kn) N < one := by
    apply lt_of_sub_pos
    have hrew : one - (one - powF (one / kn) N) = powF (one / kn) N := by
      rw [OrdField.sub_eq_add_neg, neg_sub', OrdField.add_comm, sub_add_cancel']
    rwa [hrew]
  have hlt1 : (one - powF (one / kn) N) / (one - one / kn) < one / (one - one / kn) :=
    div_lt_div_of_pos_right' hnum_lt h1r_pos
  have hsimpl : one / (one - one / kn) = kn / (kn - one) := by
    have hn_ne : kn ≠ zero := ne_of_gt' hn_pos
    have hnm1_pos : zero < kn - one := sub_pos_of_lt h1_lt_n
    have hnm1_ne : kn - one ≠ zero := ne_of_gt' hnm1_pos
    have h1r_eq : one - one / kn = (kn - one) / kn := by
      rw [sub_div', div_self' hn_ne]
    rw [h1r_eq]
    have hfrac_pos : zero < (kn - one) / kn := div_pos' hnm1_pos hn_pos
    have hfrac_ne : (kn - one) / kn ≠ zero := ne_of_gt' hfrac_pos
    have hmul : (one / ((kn - one) / kn)) * ((kn - one) / kn) =
        (kn / (kn - one)) * ((kn - one) / kn) := by
      rw [inv_mul_cancel' hfrac_ne,
          div_mul_div_comm' kn (kn - one) (kn - one) kn hnm1_ne hn_ne,
          OrdField.mul_comm kn (kn - one),
          div_self' (ne_of_gt' (mul_pos' hnm1_pos hn_pos))]
    have hdiv := congrArg (· / ((kn - one) / kn)) hmul
    rw [mul_div_cancel' _ hfrac_ne, mul_div_cancel' _ hfrac_ne] at hdiv
    exact hdiv
  rwa [← hsimpl]

end ConcreteMartingale

end MultiscalePoincare
