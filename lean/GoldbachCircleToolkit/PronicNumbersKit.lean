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
import GoldbachCircleToolkit.TetrahedralKit

/-!
# Pronic numbers

`pronic n = n * (n + 1)` is the `n`-th pronic (or oblong) number, the product
of two consecutive integers. The module proves the recurrence
`pronic (n + 1) = pronic n + 2 * (n + 1)`, identifies `pronic n` with twice the
`n`-th triangular number, proves `4 * pronic n + 1 = (2 * n + 1) ^ 2`, and
establishes strict monotonicity, evenness, and the sum identity
`3 * (∑ k ∈ Finset.range n, pronic k) + n = n ^ 3`.

*References:*
- [OEIS A002378: Pronic numbers](https://oeis.org/A002378)
- [Wikipedia: Oblong number](https://en.wikipedia.org/wiki/Oblong_number)
-/

namespace GoldbachCircleToolkit.PronicNumbers

/-- The `n`-th pronic (oblong) number, the product of `n` and `n + 1`. -/
def pronic (n : ℕ) : ℕ := n * (n + 1)

@[simp] theorem pronic_zero : pronic 0 = 0 := by
  simp [pronic]

@[simp] theorem pronic_one : pronic 1 = 2 := by
  norm_num [pronic]

@[simp] theorem pronic_two : pronic 2 = 6 := by
  norm_num [pronic]

@[simp] theorem pronic_three : pronic 3 = 12 := by
  norm_num [pronic]

@[simp] theorem pronic_four : pronic 4 = 20 := by
  norm_num [pronic]

@[simp] theorem pronic_five : pronic 5 = 30 := by
  norm_num [pronic]

/-- Extending the product of consecutive integers by the next even number. -/
theorem pronic_succ (n : ℕ) : pronic (n + 1) = pronic n + 2 * (n + 1) := by
  unfold pronic
  ring

/-- A pronic number is twice the corresponding triangular number. -/
theorem pronic_eq_two_mul_triangular (n : ℕ) :
    pronic n = 2 * Tetrahedral.triangular n := by
  unfold pronic
  exact (Tetrahedral.triangular_mul_two n).symm

/-- Four times a pronic number plus one is an odd square. -/
theorem pronic_four_mul_add_one (n : ℕ) :
    4 * pronic n + 1 = (2 * n + 1) ^ 2 := by
  unfold pronic
  ring

/-- The pronic numbers are strictly increasing. -/
theorem pronic_strictMono : StrictMono pronic := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [pronic_succ]
  omega

/-- Every pronic number is even. -/
theorem even_pronic (n : ℕ) : Even (pronic n) := by
  rw [pronic_eq_two_mul_triangular]
  exact even_two_mul _

/-- Three times the sum of the first `n` pronic numbers plus `n` is `n ^ 3`. -/
theorem three_mul_sum_pronic_add_self (n : ℕ) :
    3 * (∑ k ∈ Finset.range n, pronic k) + n = n ^ 3 := by
  induction n with
  | zero => simp [pronic]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      3 * ((∑ k ∈ Finset.range n, pronic k) + pronic n) + (n + 1)
          = (3 * (∑ k ∈ Finset.range n, pronic k) + n) + (3 * pronic n + 1) := by ring
      _ = n ^ 3 + (3 * pronic n + 1) := by rw [ih]
      _ = (n + 1) ^ 3 := by unfold pronic; ring

end GoldbachCircleToolkit.PronicNumbers
