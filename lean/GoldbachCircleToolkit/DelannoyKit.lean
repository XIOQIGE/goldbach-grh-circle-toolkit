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
# Delannoy numbers

`delannoy m n` is the Delannoy number counting lattice paths from `(0, 0)` to
`(m, n)` with steps `(1, 0)`, `(0, 1)` and `(1, 1)`. It is defined by the
recurrence

`delannoy 0 n = 1`, `delannoy m 0 = 1`, and
`delannoy (m + 1) (n + 1) = delannoy m (n + 1) + delannoy (m + 1) n + delannoy m n`.

The module proves boundary values, symmetry, positivity, strict monotonicity in
a positive coordinate, the row formulas `delannoy m 1 = 2 * m + 1`,
`delannoy 1 n = 2 * n + 1`, `delannoy 2 n = 2 * n ^ 2 + 2 * n + 1`, and the
diagonal recurrence
`centralDelannoy (n + 1) = 2 * delannoy n (n + 1) + centralDelannoy n`.
It also records the first central Delannoy numbers `1, 3, 13, 63, 321, 1683`,
proves that every central Delannoy number is odd and that the central sequence
is strictly increasing.

*References:*
- [OEIS A008288: Delannoy number array](https://oeis.org/A008288)
- [OEIS A001850: Central Delannoy numbers](https://oeis.org/A001850)
- [Wikipedia: Delannoy number](https://en.wikipedia.org/wiki/Delannoy_number)
-/

namespace GoldbachCircleToolkit.Delannoy

/-- The Delannoy number `D(m, n)`: the number of lattice paths from `(0, 0)` to
`(m, n)` using steps `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def delannoy (m n : ℕ) : ℕ :=
  match m, n with
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, n + 1 => delannoy m (n + 1) + delannoy (m + 1) n + delannoy m n
termination_by m + n
decreasing_by all_goals omega

/-- The `n`-th central Delannoy number `D(n, n)`. -/
def centralDelannoy (n : ℕ) : ℕ := delannoy n n

@[simp] theorem delannoy_zero_left (n : ℕ) : delannoy 0 n = 1 := by
  simp [delannoy]

@[simp] theorem delannoy_zero_right (n : ℕ) : delannoy n 0 = 1 := by
  cases n with
  | zero => simp
  | succ n => simp [delannoy]

@[simp] theorem centralDelannoy_zero : centralDelannoy 0 = 1 := by
  norm_num [centralDelannoy, delannoy]

@[simp] theorem centralDelannoy_one : centralDelannoy 1 = 3 := by
  norm_num [centralDelannoy, delannoy]

@[simp] theorem centralDelannoy_two : centralDelannoy 2 = 13 := by
  norm_num [centralDelannoy, delannoy]

@[simp] theorem centralDelannoy_three : centralDelannoy 3 = 63 := by
  norm_num [centralDelannoy, delannoy]

@[simp] theorem centralDelannoy_four : centralDelannoy 4 = 321 := by
  norm_num [centralDelannoy, delannoy]

@[simp] theorem centralDelannoy_five : centralDelannoy 5 = 1683 := by
  norm_num [centralDelannoy, delannoy]

/-- The Delannoy array is symmetric: `D(m, n) = D(n, m)`. -/
theorem delannoy_symm (m n : ℕ) : delannoy m n = delannoy n m := by
  suffices h : ∀ s, ∀ m n, m + n = s → delannoy m n = delannoy n m from
    h (m + n) m n rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hmn
    cases m with
    | zero => simp
    | succ m =>
      cases n with
      | zero => simp
      | succ n =>
        rw [delannoy, delannoy]
        rw [ih (m + (n + 1)) (by omega) m (n + 1) rfl,
            ih ((m + 1) + n) (by omega) (m + 1) n rfl,
            ih (m + n) (by omega) m n rfl]
        omega

/-- Every Delannoy number is positive. -/
theorem delannoy_pos (m n : ℕ) : 0 < delannoy m n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [delannoy]
          have h1 := ih (n + 1)
          have h2 := ih n
          omega

/-- Increasing a positive first coordinate strictly increases a Delannoy number. -/
theorem delannoy_lt_succ_left (m n : ℕ) :
    delannoy m (n + 1) < delannoy (m + 1) (n + 1) := by
  rw [delannoy]
  have h1 := delannoy_pos (m + 1) n
  have h2 := delannoy_pos m n
  omega

/-- Increasing a positive second coordinate strictly increases a Delannoy number. -/
theorem delannoy_lt_succ_right (m n : ℕ) :
    delannoy (n + 1) m < delannoy (n + 1) (m + 1) := by
  rw [delannoy_symm (n + 1) m, delannoy_symm (n + 1) (m + 1)]
  exact delannoy_lt_succ_left m n

/-- The second column is `D(m, 1) = 2 * m + 1`. -/
theorem delannoy_mul_one (m : ℕ) : delannoy m 1 = 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [delannoy, ih]
      simp
      omega

/-- The second row is `D(1, n) = 2 * n + 1`. -/
theorem delannoy_one_mul (n : ℕ) : delannoy 1 n = 2 * n + 1 := by
  rw [delannoy_symm 1 n]
  exact delannoy_mul_one n

/-- The third row is `D(2, n) = 2 * n ^ 2 + 2 * n + 1`. -/
theorem delannoy_two_mul (n : ℕ) : delannoy 2 n = 2 * n ^ 2 + 2 * n + 1 := by
  induction n with
  | zero => norm_num [delannoy]
  | succ n ih =>
      rw [delannoy, ih, delannoy_one_mul (n + 1), delannoy_one_mul n]
      ring

/-- The diagonal recurrence
`D(n + 1, n + 1) = 2 * D(n, n + 1) + D(n, n)`. -/
theorem centralDelannoy_succ (n : ℕ) :
    centralDelannoy (n + 1) =
      2 * delannoy n (n + 1) + centralDelannoy n := by
  unfold centralDelannoy
  rw [delannoy, delannoy_symm (n + 1) n]
  omega

/-- Every central Delannoy number is odd. -/
theorem centralDelannoy_odd (n : ℕ) : Odd (centralDelannoy n) := by
  induction n with
  | zero =>
      rw [centralDelannoy_zero]
      exact odd_one
  | succ n ih =>
      rw [centralDelannoy_succ]
      exact Even.add_odd (even_two_mul (delannoy n (n + 1))) ih

/-- The central Delannoy numbers are strictly increasing. -/
theorem centralDelannoy_lt_succ (n : ℕ) :
    centralDelannoy n < centralDelannoy (n + 1) := by
  unfold centralDelannoy
  rw [delannoy]
  have h1 := delannoy_pos n (n + 1)
  have h2 := delannoy_pos (n + 1) n
  omega

/-- The central Delannoy numbers form a strictly increasing sequence. -/
theorem centralDelannoy_strictMono : StrictMono centralDelannoy := by
  apply strictMono_nat_of_lt_succ
  exact centralDelannoy_lt_succ

end GoldbachCircleToolkit.Delannoy
