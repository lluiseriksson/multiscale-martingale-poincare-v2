/-
  OrderedFieldCore.lean
  Standalone zero-Mathlib Archimedean ordered-field core, finite sums/products,
  geometric series, Young/Cauchy-Schwarz inequalities, algebraic product
  dominance, and Rat instance for ARR-2026-6RKVSY9K529RTVRV (v2).
-/

namespace MultiscalePoincare

/-- Minimal axiomatic Archimedean ordered field interface. -/
class OrdField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, LE K, LT K where
  zero : K
  one : K
  ofNat : Nat → K
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, zero + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, one * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : K, a ≠ zero → a * (one / a) = one
  div_eq_mul_inv : ∀ a b : K, a / b = a * (one / b)
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, zero ≤ a → zero ≤ b → zero ≤ a * b
  zero_lt_one : zero < one
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = ofNat n + one
  archimedean : ∀ x : K, ∃ n : Nat, x ≤ ofNat n

export OrdField (zero one)

section FieldBasics

variable {K : Type} [OrdField K]

def two : K := one + one

theorem add_zero' (a : K) : a + zero = a := by
  rw [OrdField.add_comm, OrdField.zero_add]

theorem neg_add_cancel' (a : K) : (-a) + a = zero := by
  rw [OrdField.add_comm, OrdField.add_neg_cancel]

theorem sub_self' (a : K) : a - a = zero := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_neg_cancel]

theorem mul_one' (a : K) : a * one = a := by
  rw [OrdField.mul_comm, OrdField.one_mul]

theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrdField.mul_comm, OrdField.left_distrib, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem mul_zero' (a : K) : a * zero = zero := by
  have h1 : a * zero + a * zero = a * zero := by
    rw [← OrdField.left_distrib, OrdField.zero_add]
  have h2 := congrArg (· + (-(a * zero))) h1
  rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero'] at h2
  exact h2

theorem zero_mul' (a : K) : zero * a = zero := by
  rw [OrdField.mul_comm, mul_zero']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = zero) : -a = b := by
  have h1 := congrArg ((-a) + ·) h
  rw [← OrdField.add_assoc, neg_add_cancel', OrdField.zero_add, add_zero'] at h1
  exact h1.symm

theorem neg_neg' (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_zero' : -(zero : K) = zero :=
  neg_eq_of_add_eq_zero (OrdField.zero_add zero)

theorem sub_zero' (a : K) : a - zero = a := by
  rw [OrdField.sub_eq_add_neg, neg_zero', add_zero']

theorem zero_sub' (a : K) : zero - a = -a := by
  rw [OrdField.sub_eq_add_neg, OrdField.zero_add]

theorem add_left_comm' (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← OrdField.add_assoc, OrdField.add_comm a b, OrdField.add_assoc]

theorem add_right_comm' (a b c : K) : (a + b) + c = (a + c) + b := by
  rw [OrdField.add_assoc, OrdField.add_comm b c, ← OrdField.add_assoc]

theorem add_add_add_comm' (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [OrdField.add_assoc, add_left_comm' b c d, ← OrdField.add_assoc]

theorem mul_left_comm' (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← OrdField.mul_assoc, OrdField.mul_comm a b, OrdField.mul_assoc]

theorem mul_right_comm' (a b c : K) : (a * b) * c = (a * c) * b := by
  rw [OrdField.mul_assoc, OrdField.mul_comm b c, ← OrdField.mul_assoc]

theorem mul_mul_mul_comm' (a b c d : K) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [OrdField.mul_assoc, mul_left_comm' b c d, ← OrdField.mul_assoc]

theorem neg_add' (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_add_add_comm', OrdField.add_neg_cancel, OrdField.add_neg_cancel, OrdField.zero_add]

theorem neg_sub' (a b : K) : -(a - b) = b - a := by
  rw [OrdField.sub_eq_add_neg, neg_add', neg_neg', OrdField.add_comm, ← OrdField.sub_eq_add_neg]

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrdField.left_distrib, OrdField.add_neg_cancel, mul_zero']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  rw [OrdField.mul_comm, mul_neg', OrdField.mul_comm]

theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem left_distrib_sub' (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', ← OrdField.sub_eq_add_neg]

theorem right_distrib_sub' (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [OrdField.sub_eq_add_neg, right_distrib', neg_mul', ← OrdField.sub_eq_add_neg]

theorem add_sub_cancel' (a b : K) : (a + b) - b = a := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']

theorem sub_add_cancel' (a b : K) : (a - b) + b = a := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel', add_zero']

theorem add_left_cancel' {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 := congrArg ((-c) + ·) h
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, neg_add_cancel',
      OrdField.zero_add, OrdField.zero_add] at h1
  exact h1

theorem eq_sub_iff_add_eq' {a b c : K} : a = b - c ↔ a + c = b := by
  constructor
  · intro h; rw [h, sub_add_cancel']
  · intro h; rw [← h, add_sub_cancel']

theorem inv_mul_cancel' {a : K} (ha : a ≠ zero) : (one / a) * a = one := by
  rw [OrdField.mul_comm]
  exact OrdField.mul_inv_cancel a ha

theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ zero) : (a / b) * b = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc, inv_mul_cancel' hb, mul_one']

theorem mul_div_cancel' (a : K) {b : K} (hb : b ≠ zero) : (a * b) / b = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc, OrdField.mul_inv_cancel b hb, mul_one']

theorem div_self' {a : K} (ha : a ≠ zero) : a / a = one := by
  rw [OrdField.div_eq_mul_inv]
  exact OrdField.mul_inv_cancel a ha

theorem one_ne_zero' : (one : K) ≠ zero := by
  intro h
  have hlt := OrdField.zero_lt_one (K := K)
  rw [h] at hlt
  exact (OrdField.lt_iff_le_not_le zero zero).mp hlt |>.2 (OrdField.le_refl zero)

theorem div_one' (a : K) : a / one = a := by
  calc
    a / one = (a / one) * one := (mul_one' _).symm
    _ = a := div_mul_cancel' a one_ne_zero'

theorem zero_div' (a : K) : zero / a = zero := by
  rw [OrdField.div_eq_mul_inv, zero_mul']

theorem add_div' (a b c : K) : (a + b) / c = a / c + b / c := by
  rw [OrdField.div_eq_mul_inv (a + b) c, OrdField.div_eq_mul_inv a c,
      OrdField.div_eq_mul_inv b c, right_distrib']

theorem sub_div' (a b c : K) : (a - b) / c = a / c - b / c := by
  rw [OrdField.div_eq_mul_inv (a - b) c, OrdField.div_eq_mul_inv a c,
      OrdField.div_eq_mul_inv b c, right_distrib_sub']

theorem mul_div_assoc' (a b c : K) : (a * b) / c = a * (b / c) := by
  rw [OrdField.div_eq_mul_inv (a * b) c, OrdField.div_eq_mul_inv b c, OrdField.mul_assoc]

theorem div_mul_eq_mul_div' (a b c : K) : (a / b) * c = (a * c) / b := by
  rw [OrdField.div_eq_mul_inv a b, OrdField.div_eq_mul_inv (a * c) b, mul_right_comm']

theorem div_div' (a b c : K) (hb : b ≠ zero) (hc : c ≠ zero) : (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ zero := by
    intro h
    have h1 := congrArg ((one / b) * ·) h
    rw [← OrdField.mul_assoc, inv_mul_cancel' hb, OrdField.one_mul, mul_zero'] at h1
    exact hc h1
  calc
    (a / b) / c = ((a / b) / c) * one := (mul_one' _).symm
    _ = ((a / b) / c) * ((b * c) * (one / (b * c))) := by rw [OrdField.mul_inv_cancel (b * c) hbc]
    _ = ((((a / b) / c) * c) * b) * (one / (b * c)) := by
      rw [← OrdField.mul_assoc, OrdField.mul_comm b c, ← OrdField.mul_assoc]
    _ = ((a / b) * b) * (one / (b * c)) := by rw [div_mul_cancel' (a / b) hc]
    _ = a * (one / (b * c)) := by rw [div_mul_cancel' a hb]
    _ = a / (b * c) := (OrdField.div_eq_mul_inv a (b * c)).symm

theorem div_mul_div_comm' (a b c d : K) (hb : b ≠ zero) (hd : d ≠ zero) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_mul_eq_mul_div', ← mul_div_assoc', div_div' (a * c) d b hd hb, OrdField.mul_comm d b]

theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b :=
  (OrdField.lt_iff_le_not_le a b).mp h |>.1

theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := by
  intro heq
  have h2 := (OrdField.lt_iff_le_not_le a b).mp h |>.2
  rw [heq] at h2
  exact h2 (OrdField.le_refl b)

theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b :=
  (ne_of_lt' h).symm

theorem lt_of_le_of_lt' {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have ⟨hbc1, hbc2⟩ := (OrdField.lt_iff_le_not_le b c).mp hbc
  apply (OrdField.lt_iff_le_not_le a c).mpr
  refine ⟨OrdField.le_trans a b c hab hbc1, ?_⟩
  intro hca
  exact hbc2 (OrdField.le_trans c a b hca hab)

theorem lt_of_lt_of_le' {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have ⟨hab1, hab2⟩ := (OrdField.lt_iff_le_not_le a b).mp hab
  apply (OrdField.lt_iff_le_not_le a c).mpr
  refine ⟨OrdField.le_trans a b c hab1 hbc, ?_⟩
  intro hca
  exact hab2 (OrdField.le_trans b c a hbc hca)

theorem lt_trans' {a b c : K} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt' (le_of_lt' hab) hbc

theorem add_le_add_right' {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_le_add_left a b c h

theorem add_le_add' {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  OrdField.le_trans _ (b + c) _ (add_le_add_right' hab c) (OrdField.add_le_add_left c d b hcd)

theorem add_lt_add_left' {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  have ⟨h1, h2⟩ := (OrdField.lt_iff_le_not_le a b).mp h
  apply (OrdField.lt_iff_le_not_le (c + a) (c + b)).mpr
  refine ⟨OrdField.add_le_add_left a b c h1, ?_⟩
  intro hcb
  have hba := OrdField.add_le_add_left (c + b) (c + a) (-c) hcb
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, neg_add_cancel',
      OrdField.zero_add, OrdField.zero_add] at hba
  exact h2 hba

theorem add_lt_add_right' {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact add_lt_add_left' h c

theorem add_lt_add' {a b c d : K} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans' (add_lt_add_right' hab c) (add_lt_add_left' hcd b)

theorem add_pos' {a b : K} (ha : zero < a) (hb : zero < b) : zero < a + b := by
  have h := add_lt_add' ha hb
  rwa [OrdField.zero_add] at h

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : zero < a) (hb : zero ≤ b) : zero < a + b := by
  have h := add_le_add_right' hb a
  rw [OrdField.zero_add, OrdField.add_comm] at h
  exact lt_of_lt_of_le' ha h

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : zero ≤ a) (hb : zero < b) : zero < a + b := by
  rw [OrdField.add_comm]
  exact add_pos_of_pos_of_nonneg' hb ha

theorem add_nonneg' {a b : K} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a + b := by
  have h := add_le_add' ha hb
  rwa [OrdField.zero_add] at h

theorem sub_nonneg_of_le {a b : K} (h : b ≤ a) : zero ≤ a - b := by
  have h1 := add_le_add_right' h (-b)
  rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at h1

theorem le_of_sub_nonneg {a b : K} (h : zero ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right' h b
  rwa [OrdField.zero_add, sub_add_cancel'] at h1

theorem sub_pos_of_lt {a b : K} (h : b < a) : zero < a - b := by
  have h1 := add_lt_add_right' h (-b)
  rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at h1

theorem lt_of_sub_pos {a b : K} (h : zero < a - b) : b < a := by
  have h1 := add_lt_add_right' h b
  rwa [OrdField.zero_add, sub_add_cancel'] at h1

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ zero) : zero ≤ -a := by
  have h1 := add_le_add_right' h (-a)
  rwa [OrdField.add_neg_cancel, OrdField.zero_add] at h1

theorem sub_le_sub_left' {a b : K} (c : K) (h : b ≤ a) : c - a ≤ c - b := by
  apply le_of_sub_nonneg
  have eq1 : (c - b) - (c - a) = a - b := by
    rw [OrdField.sub_eq_add_neg (c - b), neg_sub', OrdField.sub_eq_add_neg,
        OrdField.sub_eq_add_neg, OrdField.add_comm a (-c),
        add_add_add_comm', OrdField.add_neg_cancel, OrdField.zero_add,
        OrdField.add_comm, ← OrdField.sub_eq_add_neg]
  rw [eq1]
  exact sub_nonneg_of_le h

theorem mul_le_mul_of_nonneg_left' {a b c : K} (h : a ≤ b) (hc : zero ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← left_distrib_sub']
  exact OrdField.mul_nonneg c (b - a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (h : a ≤ b) (hc : zero ≤ c) : a * c ≤ b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left' h hc

theorem mul_le_mul' {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : zero ≤ c) (hb : zero ≤ b) : a * c ≤ b * d :=
  OrdField.le_trans _ (b * c) _
    (mul_le_mul_of_nonneg_right' hab hc)
    (mul_le_mul_of_nonneg_left' hcd hb)

theorem mul_pos' {a b : K} (ha : zero < a) (hb : zero < b) : zero < a * b := by
  have hge := OrdField.mul_nonneg a b (le_of_lt' ha) (le_of_lt' hb)
  apply (OrdField.lt_iff_le_not_le zero (a * b)).mpr
  refine ⟨hge, ?_⟩
  intro hle
  have heq : a * b = zero := OrdField.le_antisymm _ _ hle hge
  have h1 := congrArg ((one / a) * ·) heq
  rw [← OrdField.mul_assoc, inv_mul_cancel' (ne_of_gt' ha), OrdField.one_mul, mul_zero'] at h1
  exact ne_of_gt' hb h1

theorem mul_lt_mul_of_pos_left' {a b c : K} (h : a < b) (hc : zero < c) : c * a < c * b := by
  apply lt_of_sub_pos
  rw [← left_distrib_sub']
  exact mul_pos' hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right' {a b c : K} (h : a < b) (hc : zero < c) : a * c < b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_left' h hc

theorem sq_nonneg' (a : K) : zero ≤ a * a := by
  rcases OrdField.le_total zero a with h | h
  · exact OrdField.mul_nonneg a a h h
  · rw [← neg_mul_neg']
    exact OrdField.mul_nonneg (-a) (-a) (neg_nonneg_of_nonpos h) (neg_nonneg_of_nonpos h)

theorem sq_pos_of_pos' {a : K} (ha : zero < a) : zero < a * a :=
  mul_pos' ha ha

theorem inv_pos' {a : K} (ha : zero < a) : zero < one / a := by
  rcases OrdField.le_total (one / a) zero with h | h
  · have hmul : zero ≤ a * (-(one / a)) :=
      OrdField.mul_nonneg a (-(one / a)) (le_of_lt' ha) (neg_nonneg_of_nonpos h)
    rw [mul_neg', OrdField.mul_inv_cancel a (ne_of_gt' ha)] at hmul
    have h1 := add_le_add_right' hmul one
    rw [OrdField.zero_add, neg_add_cancel'] at h1
    exact False.elim ((OrdField.lt_iff_le_not_le zero one).mp OrdField.zero_lt_one |>.2 h1)
  · apply (OrdField.lt_iff_le_not_le zero (one / a)).mpr
    refine ⟨h, ?_⟩
    intro hle
    have h0 : one / a = zero := OrdField.le_antisymm _ _ hle h
    have h1 := OrdField.mul_inv_cancel a (ne_of_gt' ha)
    rw [h0, mul_zero'] at h1
    exact one_ne_zero' h1.symm

theorem div_pos' {a b : K} (ha : zero < a) (hb : zero < b) : zero < a / b := by
  rw [OrdField.div_eq_mul_inv]
  exact mul_pos' ha (inv_pos' hb)

theorem div_nonneg' {a b : K} (ha : zero ≤ a) (hb : zero < b) : zero ≤ a / b := by
  rw [OrdField.div_eq_mul_inv]
  exact OrdField.mul_nonneg a (one / b) ha (le_of_lt' (inv_pos' hb))

theorem div_le_div_of_pos_right' {a b c : K} (h : a ≤ b) (hc : zero < c) : a / c ≤ b / c := by
  rw [OrdField.div_eq_mul_inv a c, OrdField.div_eq_mul_inv b c]
  exact mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos' hc))

theorem div_lt_div_of_pos_right' {a b c : K} (h : a < b) (hc : zero < c) : a / c < b / c := by
  rw [OrdField.div_eq_mul_inv a c, OrdField.div_eq_mul_inv b c]
  exact mul_lt_mul_of_pos_right' h (inv_pos' hc)

theorem le_div_of_mul_le' {a b c : K} (hc : zero < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 := div_le_div_of_pos_right' h hc
  rwa [mul_div_cancel' a (ne_of_gt' hc)] at h1

theorem div_le_of_le_mul' {a b c : K} (hc : zero < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 := div_le_div_of_pos_right' h hc
  rwa [mul_div_cancel' b (ne_of_gt' hc)] at h1

theorem div_lt_of_lt_mul' {a b c : K} (hc : zero < c) (h : a < b * c) : a / c < b := by
  have h1 := div_lt_div_of_pos_right' h hc
  rwa [mul_div_cancel' b (ne_of_gt' hc)] at h1

theorem lt_div_of_mul_lt' {a b c : K} (hc : zero < c) (h : a * c < b) : a < b / c := by
  have h1 := div_lt_div_of_pos_right' h hc
  rwa [mul_div_cancel' a (ne_of_gt' hc)] at h1

theorem one_div_le_one_div_of_le {a b : K} (ha : zero < a) (hab : a ≤ b) :
    one / b ≤ one / a := by
  have hb : zero < b := lt_of_lt_of_le' ha hab
  apply div_le_of_le_mul' hb
  have hmul : (one / a) * a ≤ (one / a) * b :=
    mul_le_mul_of_nonneg_left' hab (le_of_lt' (inv_pos' ha))
  rwa [inv_mul_cancel' (ne_of_gt' ha)] at hmul

theorem one_div_lt_one_div_of_lt {a b : K} (ha : zero < a) (hab : a < b) :
    one / b < one / a := by
  have hb : zero < b := lt_trans' ha hab
  apply div_lt_of_lt_mul' hb
  have hmul : (one / a) * a < (one / a) * b :=
    mul_lt_mul_of_pos_left' hab (inv_pos' ha)
  rwa [inv_mul_cancel' (ne_of_gt' ha)] at hmul

theorem zero_lt_two' : (zero : K) < two :=
  add_pos' OrdField.zero_lt_one OrdField.zero_lt_one

theorem ofNat_nonneg (n : Nat) : (zero : K) ≤ OrdField.ofNat n := by
  induction n with
  | zero => rw [OrdField.ofNat_zero]; exact OrdField.le_refl zero
  | succ k ih =>
    rw [OrdField.ofNat_succ]
    exact add_nonneg' ih (le_of_lt' OrdField.zero_lt_one)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (zero : K) < OrdField.ofNat n := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [OrdField.ofNat_succ]
    exact add_pos_of_nonneg_of_pos' (ofNat_nonneg k) OrdField.zero_lt_one

/-! ### Natural powers `powF` -/

def powF (a : K) : Nat → K
  | 0 => one
  | n + 1 => powF a n * a

theorem powF_zero (a : K) : powF a 0 = one := rfl
theorem powF_succ (a : K) (n : Nat) : powF a (n + 1) = powF a n * a := rfl

theorem powF_one (a : K) : powF a 1 = a := by
  simp [powF, OrdField.one_mul]

theorem powF_one_base (n : Nat) : powF (one : K) n = one := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powF_succ, ih, mul_one']

theorem powF_nonneg {a : K} (ha : zero ≤ a) (n : Nat) : zero ≤ powF a n := by
  induction n with
  | zero => exact le_of_lt' OrdField.zero_lt_one
  | succ k ih => exact OrdField.mul_nonneg _ _ ih ha

theorem powF_pos {a : K} (ha : zero < a) (n : Nat) : zero < powF a n := by
  induction n with
  | zero => exact OrdField.zero_lt_one
  | succ k ih => exact mul_pos' ih ha

theorem powF_add (a : K) (m n : Nat) : powF a (m + n) = powF a m * powF a n := by
  induction n with
  | zero => simp [powF, mul_one']
  | succ k ih =>
    rw [Nat.add_succ, powF_succ, ih, powF_succ, OrdField.mul_assoc]

theorem powF_mul_base (a b : K) (n : Nat) : powF (a * b) n = powF a n * powF b n := by
  induction n with
  | zero => simp [powF, mul_one']
  | succ k ih =>
    rw [powF_succ, ih, powF_succ, powF_succ, mul_mul_mul_comm']

theorem powF_mono {a b : K} (ha : zero ≤ a) (hab : a ≤ b) (n : Nat) :
    powF a n ≤ powF b n := by
  induction n with
  | zero => exact OrdField.le_refl one
  | succ k ih =>
    exact mul_le_mul' ih hab ha (powF_nonneg (OrdField.le_trans _ _ _ ha hab) k)

theorem powF_lt_one_of_pos_lt_one {a : K} (ha0 : zero ≤ a) (ha1 : a < one) :
    ∀ n : Nat, 0 < n → powF a n < one := by
  intro n hn
  induction n with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => simpa [powF_one] using ha1
    | succ m =>
      have hprev : powF a (m + 1) < one := ih (Nat.succ_pos m)
      rw [powF_succ]
      have h1 : powF a (m + 1) * a ≤ one * a :=
        mul_le_mul_of_nonneg_right' (le_of_lt' hprev) ha0
      rw [OrdField.one_mul] at h1
      exact lt_of_le_of_lt' h1 ha1

theorem powF_ge_one_of_ge_one {a : K} (ha : one ≤ a) (n : Nat) : one ≤ powF a n := by
  rw [← powF_one_base (K := K) n]
  exact powF_mono (le_of_lt' OrdField.zero_lt_one) ha n

/-- **Theorem 1 (Bernoulli Lower Bound over `OrdField`).**
    For any `h ≥ 0` and `n : Nat`, `1 + n * h ≤ (1 + h)^n`. -/
theorem bernoulli_lower_bound {h : K} (hh : zero ≤ h) (n : Nat) :
    one + OrdField.ofNat n * h ≤ powF (one + h) n := by
  induction n with
  | zero =>
    rw [OrdField.ofNat_zero, zero_mul', add_zero', powF_zero]
    exact OrdField.le_refl one
  | succ k ih =>
    rw [OrdField.ofNat_succ, powF_succ, right_distrib', OrdField.one_mul]
    have h1h : zero ≤ one + h := add_nonneg' (le_of_lt' OrdField.zero_lt_one) hh
    have step1 : (one + OrdField.ofNat k * h) * (one + h) ≤ powF (one + h) k * (one + h) :=
      mul_le_mul_of_nonneg_right' ih h1h
    have expand : (one + OrdField.ofNat k * h) * (one + h) =
        (one + (OrdField.ofNat k * h + h)) + (OrdField.ofNat k * h) * h := by
      rw [right_distrib' one (OrdField.ofNat k * h) (one + h),
          OrdField.one_mul, OrdField.left_distrib (OrdField.ofNat k * h) one h,
          mul_one', OrdField.add_assoc, add_left_comm' h (OrdField.ofNat k * h),
          ← OrdField.add_assoc, ← OrdField.add_assoc,
          OrdField.add_assoc one (OrdField.ofNat k * h) h]
    have hrem : zero ≤ (OrdField.ofNat k * h) * h :=
      OrdField.mul_nonneg _ _ (OrdField.mul_nonneg _ _ (ofNat_nonneg k) hh) hh
    have hbase : one + (OrdField.ofNat k * h + h) ≤
        (one + (OrdField.ofNat k * h + h)) + (OrdField.ofNat k * h) * h := by
      have h := OrdField.add_le_add_left zero ((OrdField.ofNat k * h) * h)
        (one + (OrdField.ofNat k * h + h)) hrem
      rwa [add_zero'] at h
    rw [← expand] at hbase
    exact OrdField.le_trans _ _ _ hbase step1

/-- **Theorem 2 (Archimedean Exponential Divergence).**
    For any `r > 1` and any bound `M : K`, there exists `N : Nat` with `M < r^N`. -/
theorem archimedean_pow_unbounded {r : K} (hr : one < r) (M : K) :
    ∃ N : Nat, M < powF r N := by
  have hh : zero < r - one := sub_pos_of_lt hr
  obtain ⟨n, hn⟩ := OrdField.archimedean (M / (r - one))
  refine ⟨n + 1, ?_⟩
  have h1 : M / (r - one) < OrdField.ofNat (n + 1) := by
    rw [OrdField.ofNat_succ]
    exact lt_of_le_of_lt' hn (by
      have h := add_lt_add_left' (OrdField.zero_lt_one (K := K)) (OrdField.ofNat n)
      rwa [add_zero'] at h)
  have h2 : M < OrdField.ofNat (n + 1) * (r - one) := by
    have hmul := mul_lt_mul_of_pos_right' h1 hh
    rwa [div_mul_cancel' M (ne_of_gt' hh)] at hmul
  have h3 : OrdField.ofNat (n + 1) * (r - one) < one + OrdField.ofNat (n + 1) * (r - one) := by
    have h := add_lt_add_right' (OrdField.zero_lt_one (K := K)) (OrdField.ofNat (n + 1) * (r - one))
    rwa [OrdField.zero_add] at h
  have h4 := bernoulli_lower_bound (le_of_lt' hh) (n + 1)
  have heq : one + (r - one) = r := by
    rw [OrdField.add_comm, sub_add_cancel']
  rw [heq] at h4
  exact lt_of_lt_of_le' (lt_trans' h2 h3) h4

/-! ### Finite Range Sums, Products, and Geometric Series -/

def sumRange : Nat → (Nat → K) → K
  | 0, _ => zero
  | n + 1, f => sumRange n f + f n

def prodRange : Nat → (Nat → K) → K
  | 0, _ => one
  | n + 1, f => prodRange n f * f n

theorem sumRange_zero (f : Nat → K) : sumRange 0 f = zero := rfl
theorem sumRange_succ (n : Nat) (f : Nat → K) : sumRange (n + 1) f = sumRange n f + f n := rfl
theorem prodRange_zero (f : Nat → K) : prodRange 0 f = one := rfl
theorem prodRange_succ (n : Nat) (f : Nat → K) : prodRange (n + 1) f = prodRange n f * f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → K} (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ,
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h m (Nat.lt_succ_self m)]

theorem prodRange_congr {n : Nat} {f g : Nat → K} (h : ∀ k, k < n → f k = g k) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [prodRange_succ, prodRange_succ,
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (f g : Nat → K) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange, add_zero']
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih, add_add_add_comm']

theorem sumRange_mul_left (c : K) (n : Nat) (f : Nat → K) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange, mul_zero']
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih, OrdField.left_distrib]

theorem sumRange_mul_right (c : K) (n : Nat) (f : Nat → K) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange, zero_mul']
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih, right_distrib']

theorem sumRange_nonneg {n : Nat} {f : Nat → K} (h : ∀ k, k < n → zero ≤ f k) :
    zero ≤ sumRange n f := by
  induction n with
  | zero => exact OrdField.le_refl zero
  | succ m ih =>
    rw [sumRange_succ]
    exact add_nonneg' (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem sumRange_le_sumRange {n : Nat} {f g : Nat → K} (h : ∀ k, k < n → f k ≤ g k) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact OrdField.le_refl zero
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ]
    exact add_le_add' (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem sumRange_const (n : Nat) (c : K) : sumRange n (fun _ => c) = OrdField.ofNat n * c := by
  induction n with
  | zero => rw [sumRange_zero, OrdField.ofNat_zero, zero_mul']
  | succ m ih =>
    rw [sumRange_succ, ih, OrdField.ofNat_succ, right_distrib', OrdField.one_mul]

theorem sumRange_shift (m n : Nat) (f : Nat → K) :
    sumRange (m + n) f = sumRange m f + sumRange n (fun j => f (m + j)) := by
  induction n with
  | zero => simp [sumRange, add_zero']
  | succ k ih =>
    rw [Nat.add_succ, sumRange_succ, ih, sumRange_succ, OrdField.add_assoc]

theorem prodRange_shift (m n : Nat) (f : Nat → K) :
    prodRange (m + n) f = prodRange m f * prodRange n (fun j => f (m + j)) := by
  induction n with
  | zero => simp [prodRange, mul_one']
  | succ k ih =>
    rw [Nat.add_succ, prodRange_succ, ih, prodRange_succ, OrdField.mul_assoc]

theorem prodRange_pos {n : Nat} {f : Nat → K} (h : ∀ k, k < n → zero < f k) :
    zero < prodRange n f := by
  induction n with
  | zero => exact OrdField.zero_lt_one
  | succ m ih =>
    rw [prodRange_succ]
    exact mul_pos' (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem prodRange_nonneg {n : Nat} {f : Nat → K} (h : ∀ k, k < n → zero ≤ f k) :
    zero ≤ prodRange n f := by
  induction n with
  | zero => exact le_of_lt' OrdField.zero_lt_one
  | succ m ih =>
    rw [prodRange_succ]
    exact OrdField.mul_nonneg _ _ (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem prodRange_le_prodRange {n : Nat} {f g : Nat → K}
    (hf : ∀ k, k < n → zero ≤ f k) (hfg : ∀ k, k < n → f k ≤ g k) :
    prodRange n f ≤ prodRange n g := by
  induction n with
  | zero => exact OrdField.le_refl one
  | succ m ih =>
    rw [prodRange_succ, prodRange_succ]
    have hpm : zero ≤ prodRange m g :=
      prodRange_nonneg (fun k hk => OrdField.le_trans _ _ _ (hf k (Nat.lt_succ_of_lt hk)) (hfg k (Nat.lt_succ_of_lt hk)))
    exact mul_le_mul'
      (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)) (fun k hk => hfg k (Nat.lt_succ_of_lt hk)))
      (hfg m (Nat.lt_succ_self m)) (hf m (Nat.lt_succ_self m)) hpm

theorem prodRange_const (n : Nat) (c : K) : prodRange n (fun _ => c) = powF c n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [prodRange_succ, powF_succ, ih]

theorem sumRange_sub (n : Nat) (f g : Nat → K) :
    sumRange n (fun k => f k - g k) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange, sub_self']
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, neg_add',
        add_add_add_comm']

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → K) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    induction n with
    | zero => rfl
    | succ k ih => rw [sumRange_succ, ← ih, sumRange_zero, add_zero']
  | succ m' ih =>
    rw [sumRange_succ, ih, ← sumRange_add]
    exact sumRange_congr (fun j _ => (sumRange_succ m' (fun i => f i j)).symm)

/-- **Theorem 3 (Exact Telescoping Sum Identity).** -/
theorem sumRange_telescope (n : Nat) (a : Nat → K) :
    sumRange n (fun k => a (k + 1) - a k) = a n - a 0 := by
  induction n with
  | zero => rw [sumRange_zero, sub_self']
  | succ m ih =>
    rw [sumRange_succ, ih, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg]
    calc
      (a m + -(a 0)) + (a (m + 1) + -(a m))
          = (a (m + 1) + -(a m)) + (a m + -(a 0)) := OrdField.add_comm _ _
      _ = a (m + 1) + ((-(a m) + a m) + -(a 0)) := by rw [OrdField.add_assoc, OrdField.add_assoc]
      _ = a (m + 1) + -(a 0) := by rw [neg_add_cancel', OrdField.zero_add]

/-- **Theorem 4 (Exact Geometric Sum Identity).**
    `(1 - r) * sum_{k=0}^{N-1} r^k = 1 - r^N` for every `r` in `OrdField`. -/
theorem geom_sum_mul_identity (r : K) (N : Nat) :
    (one - r) * sumRange N (fun k => powF r k) = one - powF r N := by
  induction N with
  | zero => rw [sumRange_zero, mul_zero', powF_zero, sub_self']
  | succ m ih =>
    rw [sumRange_succ, OrdField.left_distrib, ih, powF_succ, right_distrib_sub', OrdField.one_mul,
        OrdField.mul_comm r (powF r m),
        OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg]
    calc
      (one + -(powF r m)) + (powF r m + -(powF r m * r))
          = one + ((-(powF r m) + powF r m) + -(powF r m * r)) := by
            rw [OrdField.add_assoc, OrdField.add_assoc]
      _ = one + -(powF r m * r) := by rw [neg_add_cancel', OrdField.zero_add]

theorem geom_sum_subcritical_eq {r : K} (hr : r ≠ one) (N : Nat) :
    sumRange N (fun k => powF r k) = (one - powF r N) / (one - r) := by
  have hne : one - r ≠ zero := by
    intro h
    have h1 := congrArg (· + r) h
    rw [sub_add_cancel', OrdField.zero_add] at h1
    exact hr h1.symm
  calc
    sumRange N (fun k => powF r k)
        = (sumRange N (fun k => powF r k) * (one - r)) / (one - r) := (mul_div_cancel' _ hne).symm
    _ = ((one - r) * sumRange N (fun k => powF r k)) / (one - r) := by rw [OrdField.mul_comm]
    _ = (one - powF r N) / (one - r) := by rw [geom_sum_mul_identity]

theorem geom_sum_supercritical_eq {r : K} (hr : r ≠ one) (N : Nat) :
    sumRange N (fun k => powF r k) = (powF r N - one) / (r - one) := by
  have hne : r - one ≠ zero := by
    intro h
    have h1 := congrArg (· + one) h
    rw [sub_add_cancel', OrdField.zero_add] at h1
    exact hr h1
  have hmul : (r - one) * sumRange N (fun k => powF r k) = powF r N - one := by
    have h := congrArg (- ·) (geom_sum_mul_identity r N)
    rw [← neg_mul', neg_sub', neg_sub'] at h
    exact h
  calc
    sumRange N (fun k => powF r k)
        = (sumRange N (fun k => powF r k) * (r - one)) / (r - one) := (mul_div_cancel' _ hne).symm
    _ = ((r - one) * sumRange N (fun k => powF r k)) / (r - one) := by rw [OrdField.mul_comm]
    _ = (powF r N - one) / (r - one) := by rw [hmul]

/-! ### Young's Inequality and Weighted Cauchy-Schwarz -/

/-- **Theorem 5 (Young's Parameterized Square Inequality).**
    For all `a, b : K` and `δ > 0`,
    `(a + b)^2 ≤ (1 + δ) a^2 + (1 + 1/δ) b^2`. -/
theorem young_sq_ineq {δ : K} (hδ : zero < δ) (a b : K) :
    (a + b) * (a + b) ≤ (one + δ) * (a * a) + (one + one / δ) * (b * b) := by
  have hne := ne_of_gt' hδ
  have hnonneg : zero ≤ (δ * a - b) * (δ * a - b) / δ :=
    div_nonneg' (sq_nonneg' (δ * a - b)) hδ
  have hsq : (δ * a - b) * (δ * a - b) / δ =
      δ * (a * a) - two * (a * b) + (one / δ) * (b * b) := by
    rw [left_distrib_sub', right_distrib_sub', right_distrib_sub']
    have t1 : (δ * a) * (δ * a) / δ = δ * (a * a) := by
      have eq1 : (δ * a) * (δ * a) = (δ * (a * a)) * δ := by
        rw [mul_mul_mul_comm', OrdField.mul_comm (δ * δ) (a * a),
            ← OrdField.mul_assoc, OrdField.mul_comm (a * a) δ]
      rw [eq1, mul_div_cancel' _ hne]
    have t2 : (b * (δ * a)) / δ = a * b := by
      have eq1 : b * (δ * a) = (a * b) * δ := by
        rw [OrdField.mul_comm δ a, ← OrdField.mul_assoc, OrdField.mul_comm b a]
      rw [eq1, mul_div_cancel' _ hne]
    have t3 : ((δ * a) * b) / δ = a * b := by
      rw [OrdField.mul_comm (δ * a) b]; exact t2
    have t4 : (b * b) / δ = (one / δ) * (b * b) := by
      rw [OrdField.div_eq_mul_inv (b * b) δ, OrdField.mul_comm]
    rw [sub_div', sub_div', sub_div', t1, t2, t3, t4]
    rw [two, right_distrib', OrdField.one_mul]
    rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
        OrdField.sub_eq_add_neg, neg_add', neg_add', neg_neg',
        OrdField.add_assoc, ← OrdField.add_assoc (-(a * b)) (-(a * b)), ← OrdField.add_assoc]
  have hsum : (a + b) * (a + b) + (δ * a - b) * (δ * a - b) / δ =
      (one + δ) * (a * a) + (one + one / δ) * (b * b) := by
    rw [hsq]
    have h1 : (a + b) * (a + b) = (a * a + two * (a * b)) + b * b := by
      rw [OrdField.left_distrib, right_distrib', right_distrib', OrdField.mul_comm b a,
          two, right_distrib', OrdField.one_mul,
          OrdField.add_assoc, ← OrdField.add_assoc (a * b) (a * b), ← OrdField.add_assoc]
    rw [h1, right_distrib', right_distrib', OrdField.one_mul, OrdField.one_mul]
    rw [OrdField.sub_eq_add_neg]
    calc
      ((a * a + two * (a * b)) + b * b) + ((δ * (a * a) + -(two * (a * b))) + (one / δ) * (b * b))
          = ((a * a + two * (a * b)) + (δ * (a * a) + -(two * (a * b)))) +
            (b * b + (one / δ) * (b * b)) := add_add_add_comm' _ _ _ _
      _ = ((a * a + δ * (a * a)) + (two * (a * b) + -(two * (a * b)))) +
          (b * b + (one / δ) * (b * b)) := by
            rw [add_add_add_comm' (a * a) (two * (a * b)) (δ * (a * a)) (-(two * (a * b)))]
      _ = (a * a + δ * (a * a)) + (b * b + (one / δ) * (b * b)) := by
          rw [OrdField.add_neg_cancel, add_zero']
  have hle := OrdField.add_le_add_left zero ((δ * a - b) * (δ * a - b) / δ) ((a + b) * (a + b)) hnonneg
  rw [add_zero', hsum] at hle
  exact hle

/-- **Theorem 6 (Weighted Cauchy-Schwarz Inequality over `sumRange`).** -/
theorem cauchy_schwarz_weighted (n : Nat) (p a b : Nat → K)
    (hp : ∀ k, k < n → zero ≤ p k) :
    (sumRange n (fun k => p k * (a k * b k))) * (sumRange n (fun k => p k * (a k * b k))) ≤
    (sumRange n (fun k => p k * (a k * a k))) * (sumRange n (fun k => p k * (b k * b k))) := by
  have hdouble : zero ≤ sumRange n (fun i => sumRange n (fun j =>
      p i * p j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)))) := by
    apply sumRange_nonneg
    intro i hi
    apply sumRange_nonneg
    intro j hj
    exact OrdField.mul_nonneg _ _ (OrdField.mul_nonneg _ _ (hp i hi) (hp j hj)) (sq_nonneg' _)
  have hexpand : sumRange n (fun i => sumRange n (fun j =>
      p i * p j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)))) =
      two * ((sumRange n (fun k => p k * (a k * a k))) * (sumRange n (fun k => p k * (b k * b k))) -
             (sumRange n (fun k => p k * (a k * b k))) * (sumRange n (fun k => p k * (a k * b k)))) := by
    have term_eq : ∀ i j,
        p i * p j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)) =
        ((p i * (a i * a i)) * (p j * (b j * b j)) + (p i * (b i * b i)) * (p j * (a j * a j))) -
        two * ((p i * (a i * b i)) * (p j * (a j * b j))) := by
      intro i j
      have sq_exp : (a i * b j - a j * b i) * (a i * b j - a j * b i) =
          ((a i * a i) * (b j * b j) + (b i * b i) * (a j * a j)) -
          two * ((a i * b i) * (a j * b j)) := by
        rw [left_distrib_sub', right_distrib_sub', right_distrib_sub']
        have s1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := mul_mul_mul_comm' _ _ _ _
        have s2 : (a j * b i) * (a j * b i) = (b i * b i) * (a j * a j) := by
          rw [mul_mul_mul_comm', OrdField.mul_comm (a j * a j)]
        have s3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
          rw [mul_mul_mul_comm' (a i) (b j) (a j) (b i),
              OrdField.mul_comm (b j) (b i),
              mul_mul_mul_comm' (a i) (a j) (b i) (b j)]
        have s4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
          rw [OrdField.mul_comm, s3]
        rw [s1, s2, s3, s4, two, right_distrib', OrdField.one_mul]
        rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
            OrdField.sub_eq_add_neg, neg_add', neg_add', neg_neg']
        rw [OrdField.add_comm (-((a i * b i) * (a j * b j))) ((b i * b i) * (a j * a j)),
            add_add_add_comm']
      rw [sq_exp, left_distrib_sub', OrdField.left_distrib,
          mul_mul_mul_comm' (p i) (p j) (a i * a i) (b j * b j),
          mul_mul_mul_comm' (p i) (p j) (b i * b i) (a j * a j),
          mul_left_comm' (p i * p j) two,
          mul_mul_mul_comm' (p i) (p j) (a i * b i) (a j * b j)]
    have hrewrite : sumRange n (fun i => sumRange n (fun j =>
        p i * p j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)))) =
      sumRange n (fun i => sumRange n (fun j =>
        ((p i * (a i * a i)) * (p j * (b j * b j)) + (p i * (b i * b i)) * (p j * (a j * a j))) -
        two * ((p i * (a i * b i)) * (p j * (a j * b j))))) :=
      sumRange_congr (fun i _ => sumRange_congr (fun j _ => term_eq i j))
    rw [hrewrite]
    have hsplit1 : sumRange n (fun i => sumRange n (fun j =>
        (p i * (a i * a i)) * (p j * (b j * b j)))) =
        (sumRange n (fun i => p i * (a i * a i))) * (sumRange n (fun j => p j * (b j * b j))) := by
      rw [sumRange_congr (fun i _ => sumRange_mul_left (p i * (a i * a i)) n (fun j => p j * (b j * b j))),
          sumRange_mul_right]
    have hsplit2 : sumRange n (fun i => sumRange n (fun j =>
        (p i * (b i * b i)) * (p j * (a j * a j)))) =
        (sumRange n (fun i => p i * (a i * a i))) * (sumRange n (fun j => p j * (b j * b j))) := by
      rw [sumRange_congr (fun i _ => sumRange_mul_left (p i * (b i * b i)) n (fun j => p j * (a j * a j))),
          sumRange_mul_right]
      exact OrdField.mul_comm (sumRange n (fun i => p i * (b i * b i)))
        (sumRange n (fun j => p j * (a j * a j)))
    have hsplit3 : sumRange n (fun i => sumRange n (fun j =>
        (two : K) * ((p i * (a i * b i)) * (p j * (a j * b j))))) =
        (two : K) * ((sumRange n (fun i => p i * (a i * b i))) * (sumRange n (fun j => p j * (a j * b j)))) := by
      rw [sumRange_congr (fun i _ => sumRange_mul_left (two : K) n (fun j => (p i * (a i * b i)) * (p j * (a j * b j)))),
          sumRange_mul_left,
          sumRange_congr (fun i _ => sumRange_mul_left (p i * (a i * b i)) n (fun j => p j * (a j * b j))),
          sumRange_mul_right]
    simp only [sumRange_sub, sumRange_add]
    rw [hsplit1, hsplit2, hsplit3, left_distrib_sub', two,
        right_distrib' (one : K) (one : K), right_distrib' (one : K) (one : K),
        OrdField.one_mul, OrdField.one_mul]
  rw [hexpand] at hdouble
  have hsub : zero ≤ (sumRange n (fun k => p k * (a k * a k))) * (sumRange n (fun k => p k * (b k * b k))) -
                     (sumRange n (fun k => p k * (a k * b k))) * (sumRange n (fun k => p k * (a k * b k))) := by
    have hdiv := div_nonneg' hdouble zero_lt_two'
    rw [OrdField.mul_comm two, mul_div_cancel' _ (ne_of_gt' zero_lt_two')] at hdiv
    exact hdiv
  exact le_of_sub_nonneg hsub

/-! ### Algebraic Dominance of Triangular Product over Global Absorption -/

private theorem one_sub_add_mul_one_add_id (S w : K) :
    (one - (S + w)) * (one + w) + (S * w + w * w) = one - S := by
  rw [OrdField.left_distrib (one - (S + w)) one w, mul_one',
      right_distrib_sub' one (S + w) w, OrdField.one_mul, right_distrib' S w w]
  rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
      neg_add', neg_add']
  have hcancel : (-(S * w) + -(w * w)) + (S * w + w * w) = zero := by
    rw [add_add_add_comm', neg_add_cancel', neg_add_cancel', OrdField.zero_add]
  calc
    ((one + (-S + -w)) + (w + (-(S * w) + -(w * w)))) + (S * w + w * w)
        = (one + (-S + -w)) + ((w + (-(S * w) + -(w * w))) + (S * w + w * w)) :=
          OrdField.add_assoc _ _ _
    _ = (one + (-S + -w)) + (w + ((-(S * w) + -(w * w)) + (S * w + w * w))) := by
          rw [OrdField.add_assoc w (-(S * w) + -(w * w)) (S * w + w * w)]
    _ = (one + (-S + -w)) + (w + zero) := by rw [hcancel]
    _ = one + (-S + (-w + w)) := by
          rw [add_zero', OrdField.add_assoc, OrdField.add_assoc]
    _ = one + -S := by rw [neg_add_cancel', add_zero']

/-- **Theorem 7 (Algebraic Product Dominance — Weak Form).**
    For any `N : Nat` and weights `w : Nat → K` with `w k ≥ 0`,
    `(1 - ∑_{k<N} w k) * ∏_{k<N} (1 + w k) ≤ 1`.
    Proved purely algebraically over any `OrdField` without exponential functions. -/
theorem prod_one_add_mul_one_sub_sum_le_one (N : Nat) (w : Nat → K)
    (hw : ∀ k, k < N → zero ≤ w k) :
    (one - sumRange N w) * prodRange N (fun k => one + w k) ≤ one := by
  induction N with
  | zero =>
    rw [sumRange_zero, prodRange_zero, sub_zero', mul_one']
    exact OrdField.le_refl one
  | succ m ih =>
    have hwm : zero ≤ w m := hw m (Nat.lt_succ_self m)
    have hS : zero ≤ sumRange m w := sumRange_nonneg (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hP : zero ≤ prodRange m (fun k => one + w k) :=
      prodRange_nonneg (fun k hk => add_nonneg' (le_of_lt' OrdField.zero_lt_one) (hw k (Nat.lt_succ_of_lt hk)))
    have hih := ih (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    rw [sumRange_succ, prodRange_succ]
    have hstep : (one - (sumRange m w + w m)) * (one + w m) ≤ one - sumRange m w := by
      have hrem : zero ≤ sumRange m w * w m + w m * w m :=
        add_nonneg' (OrdField.mul_nonneg _ _ hS hwm) (sq_nonneg' (w m))
      have hle := OrdField.add_le_add_left zero (sumRange m w * w m + w m * w m)
        ((one - (sumRange m w + w m)) * (one + w m)) hrem
      rwa [add_zero', one_sub_add_mul_one_add_id] at hle
    have hrew : (one - (sumRange m w + w m)) * (prodRange m (fun k => one + w k) * (one + w m)) =
        ((one - (sumRange m w + w m)) * (one + w m)) * prodRange m (fun k => one + w k) := by
      rw [OrdField.mul_comm (prodRange m (fun k => one + w k)) (one + w m), ← OrdField.mul_assoc]
    rw [hrew]
    exact OrdField.le_trans _ _ _ (mul_le_mul_of_nonneg_right' hstep hP) hih

/-- **Theorem 8 (Strict Algebraic Product Dominance on `(0, 1)`).**
    If `w k ≥ 0` for all `k < N`, `∑_{k<N} w k < 1`, and at least one `w k₀ > 0`,
    then `∏_{k<N} (1 + w k) < 1 / (1 - ∑_{k<N} w k)`. -/
theorem prod_one_add_lt_inv_one_sub_sum (N : Nat) (w : Nat → K)
    (hw : ∀ k, k < N → zero ≤ w k)
    (hsum_lt : sumRange N w < one)
    (hpos : ∃ k, k < N ∧ zero < w k) :
    prodRange N (fun k => one + w k) < one / (one - sumRange N w) := by
  have hden : zero < one - sumRange N w := sub_pos_of_lt hsum_lt
  apply lt_div_of_mul_lt' hden
  rw [OrdField.mul_comm]
  induction N with
  | zero =>
    obtain ⟨k, hk, _⟩ := hpos
    exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    have hwm : zero ≤ w m := hw m (Nat.lt_succ_self m)
    have hS : zero ≤ sumRange m w := sumRange_nonneg (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hP_pos : zero < prodRange m (fun k => one + w k) :=
      prodRange_pos (fun k hk => add_pos_of_pos_of_nonneg' OrdField.zero_lt_one (hw k (Nat.lt_succ_of_lt hk)))
    have hwm_le : sumRange m w ≤ sumRange (m + 1) w := by
      rw [sumRange_succ]
      have h := OrdField.add_le_add_left zero (w m) (sumRange m w) hwm
      rwa [add_zero'] at h
    have hSm_lt : sumRange m w < one := lt_of_le_of_lt' hwm_le hsum_lt
    obtain ⟨k0, hk0, hwk0⟩ := hpos
    rw [sumRange_succ, prodRange_succ]
    rw [OrdField.mul_comm (prodRange m (fun k => one + w k)) (one + w m), ← OrdField.mul_assoc]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk0) with hlt | heq
    · have hih := ih (fun k hk => hw k (Nat.lt_succ_of_lt hk)) hSm_lt ⟨k0, hlt, hwk0⟩ (sub_pos_of_lt hSm_lt)
      have hrem : zero ≤ sumRange m w * w m + w m * w m :=
        add_nonneg' (OrdField.mul_nonneg _ _ hS hwm) (sq_nonneg' (w m))
      have hstep : (one - (sumRange m w + w m)) * (one + w m) ≤ one - sumRange m w := by
        have h := OrdField.add_le_add_left zero (sumRange m w * w m + w m * w m)
          ((one - (sumRange m w + w m)) * (one + w m)) hrem
        rwa [add_zero', one_sub_add_mul_one_add_id] at h
      exact lt_of_le_of_lt' (mul_le_mul_of_nonneg_right' hstep (le_of_lt' hP_pos)) hih
    · have hwm_pos : zero < w m := by rwa [← heq]
      have hrem_pos : zero < sumRange m w * w m + w m * w m :=
        add_pos_of_nonneg_of_pos' (OrdField.mul_nonneg _ _ hS hwm) (sq_pos_of_pos' hwm_pos)
      have hstep_lt : (one - (sumRange m w + w m)) * (one + w m) < one - sumRange m w := by
        have h := add_lt_add_left' hrem_pos ((one - (sumRange m w + w m)) * (one + w m))
        rwa [add_zero', one_sub_add_mul_one_add_id] at h
      have hle1 := prod_one_add_mul_one_sub_sum_le_one m w (fun k hk => hw k (Nat.lt_succ_of_lt hk))
      exact lt_of_lt_of_le' (mul_lt_mul_of_pos_right' hstep_lt hP_pos) hle1

/-- **Theorem 9 (Tail-Splitting Uniform Product Bound without `exp`).**
    If `w k ≥ 0` for all `k` and the tail beyond `K0` has all partial sums `≤ S < 1`,
    then for ALL `N : Nat`, `∏_{k<N} (1 + w k) ≤ (∏_{k<K0} (1 + w k)) / (1 - S)`. -/
theorem prod_tail_split_uniform_bound (w : Nat → K) (K0 : Nat) (S : K)
    (hw : ∀ k, zero ≤ w k)
    (hS_lt : S < one)
    (htail : ∀ M : Nat, sumRange M (fun j => w (K0 + j)) ≤ S) :
    ∀ N : Nat, prodRange N (fun k => one + w k) ≤
      prodRange K0 (fun k => one + w k) / (one - S) := by
  have h1S : zero < one - S := sub_pos_of_lt hS_lt
  intro N
  rcases Nat.le_total N K0 with hle | hge
  · have hdiff : ∃ d, K0 = N + d := ⟨K0 - N, (Nat.add_sub_of_le hle).symm⟩
    obtain ⟨d, hd⟩ := hdiff
    have hP_ge1 : one ≤ prodRange d (fun j => one + w (N + j)) := by
      have hconst : prodRange d (fun _ => (one : K)) = one := by
        rw [prodRange_const, powF_one_base]
      have hle_p : prodRange d (fun _ => (one : K)) ≤ prodRange d (fun j => one + w (N + j)) :=
        prodRange_le_prodRange (fun _ _ => le_of_lt' OrdField.zero_lt_one)
          (fun j _ => by
            have h := OrdField.add_le_add_left zero (w (N + j)) one (hw (N + j))
            rwa [add_zero'] at h)
      rwa [hconst] at hle_p
    have hPN_nonneg : zero ≤ prodRange N (fun k => one + w k) :=
      prodRange_nonneg (fun k _ => add_nonneg' (le_of_lt' OrdField.zero_lt_one) (hw k))
    have hPK_ge : prodRange N (fun k => one + w k) ≤ prodRange K0 (fun k => one + w k) := by
      rw [hd, prodRange_shift]
      have h := mul_le_mul_of_nonneg_left' hP_ge1 hPN_nonneg
      rwa [mul_one'] at h
    have hS_nonneg : zero ≤ S := by
      have h0 := htail 0
      rwa [sumRange_zero] at h0
    have h1S_le1 : one - S ≤ one := by
      have h := sub_le_sub_left' (one : K) hS_nonneg
      rwa [sub_zero'] at h
    apply le_div_of_mul_le' h1S
    have h1 : prodRange N (fun k => one + w k) * (one - S) ≤ prodRange N (fun k => one + w k) * one :=
      mul_le_mul_of_nonneg_left' h1S_le1 hPN_nonneg
    rw [mul_one'] at h1
    exact OrdField.le_trans _ _ _ h1 hPK_ge
  · have hdiff : ∃ M, N = K0 + M := ⟨N - K0, (Nat.add_sub_of_le hge).symm⟩
    obtain ⟨M, hM⟩ := hdiff
    rw [hM, prodRange_shift]
    have htail_le : prodRange M (fun j => one + w (K0 + j)) ≤ one / (one - S) := by
      have hdom := prod_one_add_mul_one_sub_sum_le_one M (fun j => w (K0 + j)) (fun j _ => hw (K0 + j))
      have h1sub : one - S ≤ one - sumRange M (fun j => w (K0 + j)) :=
        sub_le_sub_left' one (htail M)
      have hPM_nonneg : zero ≤ prodRange M (fun j => one + w (K0 + j)) :=
        prodRange_nonneg (fun j _ => add_nonneg' (le_of_lt' OrdField.zero_lt_one) (hw (K0 + j)))
      have hmul : (one - S) * prodRange M (fun j => one + w (K0 + j)) ≤ one :=
        OrdField.le_trans _ _ _ (mul_le_mul_of_nonneg_right' h1sub hPM_nonneg) hdom
      apply le_div_of_mul_le' h1S
      rwa [OrdField.mul_comm]
    have hPK_nonneg : zero ≤ prodRange K0 (fun k => one + w k) :=
      prodRange_nonneg (fun k _ => add_nonneg' (le_of_lt' OrdField.zero_lt_one) (hw k))
    have hmul := mul_le_mul_of_nonneg_left' htail_le hPK_nonneg
    rwa [← OrdField.div_eq_mul_inv] at hmul

end FieldBasics

/-- Concrete Archimedean `OrdField` instance for Lean 4's built-in exact rational numbers `Rat`. -/
instance instOrdFieldRat : OrdField Rat where
  zero := (0 : Rat)
  one := (1 : Rat)
  ofNat n := (n : Rat)
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv_cancel := fun a ha => by
    have h1 : (1 : Rat) / a = a⁻¹ := by rw [Rat.div_def, Rat.one_mul]
    rw [h1, Rat.mul_inv_cancel a ha]
  div_eq_mul_inv := fun a b => by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  le_refl := fun _ => Rat.le_refl
  le_trans := fun _ _ _ => Rat.le_trans
  le_antisymm := fun _ _ => Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      exact ⟨Rat.le_of_lt h, fun hba => Rat.not_lt.mpr hba h⟩
    · intro ⟨_, hnba⟩
      exact Rat.not_le.mp hnba
  add_le_add_left := fun a b c h => by
    have := Rat.add_le_add_right (c := c).mpr h
    rw [Rat.add_comm a c, Rat.add_comm b c] at this
    exact this
  mul_nonneg := fun _ _ => Rat.mul_nonneg
  zero_lt_one := by decide
  ofNat_zero := rfl
  ofNat_succ := fun n => by simp [Rat.natCast_add]
  archimedean := fun x => by
    refine ⟨x.num.natAbs, ?_⟩
    rw [← Rat.not_lt, Rat.lt_iff]
    have hden_ge1 : (1 : Int) ≤ (x.den : Int) := Int.ofNat_le.mpr x.den_pos
    have h1 : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
    have h2 : (x.num.natAbs : Int) ≤ (x.num.natAbs : Int) * (x.den : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left hden_ge1 (Int.natCast_nonneg x.num.natAbs)
      simpa using hm
    have h3 : x.num ≤ (x.num.natAbs : Int) * (x.den : Int) := Int.le_trans h1 h2
    have hnat_num : ((x.num.natAbs : Rat)).num = (x.num.natAbs : Int) := rfl
    have hnat_den : ((x.num.natAbs : Rat)).den = 1 := rfl
    rw [hnat_num, hnat_den]
    omega

end MultiscalePoincare
