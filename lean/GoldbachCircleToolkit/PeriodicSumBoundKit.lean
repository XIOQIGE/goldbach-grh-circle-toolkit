/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Partial sums of a periodic zero-mean sequence

Let `f : ℕ → E` be `q`-periodic (`f (q + n) = f n`) with mean zero over a full period,
`∑ n ∈ range q, f n = 0`, and uniformly bounded, `‖f n‖ ≤ D`.  Then every partial sum is
bounded by one full period's worth of the pointwise bound:

`‖∑ n ∈ range N, f n‖ ≤ q * D`.

The proof writes `N = q * (N / q) + N % q`, observes that a whole number of periods sums to
`0` (`sum_range_periodic_mul`), and bounds the remaining `N % q < q` terms.

*References:*
- [Wikipedia: Periodic sequence](https://en.wikipedia.org/wiki/Periodic_sequence)
-/

namespace GoldbachCircleToolkit.PeriodicSumBoundKit

/-- Iterating `q`-periodicity: `f (k * q + x) = f x`. -/
theorem shift_periodic {E : Type*} {f : ℕ → E} {q : ℕ} (hp : ∀ n, f (q + n) = f n) :
    ∀ k x, f (k * q + x) = f x := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
      intro x
      have h : (k + 1) * q + x = q + (k * q + x) := by ring
      rw [h, hp, ih]

/-- A whole number of periods sums to the period sum, scaled by the number of periods. -/
theorem sum_range_periodic_mul {E : Type*} [AddCommMonoid E] {f : ℕ → E} {q : ℕ}
    (hp : ∀ n, f (q + n) = f n) (m : ℕ) :
    ∑ n ∈ Finset.range (m * q), f n = m • ∑ n ∈ Finset.range q, f n := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have h2 : ∑ x ∈ Finset.range q, f (m * q + x) = ∑ x ∈ Finset.range q, f x := by
        apply Finset.sum_congr rfl
        intro x _
        exact shift_periodic hp m x
      rw [h2, succ_nsmul]

/-- A `q`-periodic, zero-mean, `D`-bounded sequence has all partial sums bounded by `q * D`. -/
theorem periodic_sum_norm_le_mul {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} {q : ℕ} {D : ℝ}
    (hq : 0 < q) (hD : 0 ≤ D) (hp : ∀ n, f (q + n) = f n)
    (hz : ∑ n ∈ Finset.range q, f n = 0) (hb : ∀ n, ‖f n‖ ≤ D) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f n‖ ≤ q * D := by
  set m := N / q
  set r := N % q
  have hN : N = m * q + r := by
    have h := Nat.div_add_mod N q
    rw [Nat.mul_comm] at h
    exact h.symm
  rw [hN, Finset.sum_range_add]
  have h1 : ∑ n ∈ Finset.range (m * q), f n = 0 := by
    rw [sum_range_periodic_mul hp m, hz, smul_zero]
  rw [h1, zero_add]
  calc ‖∑ x ∈ Finset.range r, f (m * q + x)‖
      = ‖∑ x ∈ Finset.range r, f x‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          exact shift_periodic hp m x
    _ ≤ ∑ x ∈ Finset.range r, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ Finset.range r, D := Finset.sum_le_sum (fun x _ => hb x)
    _ = r * D := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * D := by
          apply mul_le_mul_of_nonneg_right _ hD
          exact_mod_cast Nat.le_of_lt (Nat.mod_lt N hq)

end GoldbachCircleToolkit.PeriodicSumBoundKit
