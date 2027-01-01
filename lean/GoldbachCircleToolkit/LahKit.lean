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
# Lah numbers

`lah n k` is the Lah number `L(n, k)`, the number of ways to partition an
`n`-element set into `k` nonempty linearly ordered blocks. The numbers are
defined for all `n, k : ℕ` by the integer recurrence

`lah 0 0 = 1`, `lah 0 (k + 1) = 0`, `lah (n + 1) 0 = 0`, and
`lah (n + 1) (k + 1) = lah n k + (n + k + 1) * lah n (k + 1)`.

The module records the first values, proves that `L(n, k) = 0` for `k > n`,
that `L(n, n) = 1`, that `L(n, k) > 0` for `1 ≤ k ≤ n`, that
`L(n + 1, n) = (n + 1) * n`, and that the first column is the factorial
sequence `L(n + 1, 1) = (n + 1)!`.

*References:*
- [OEIS A105278: Lah triangle](https://oeis.org/A105278)
- [OEIS A000262: Sets of lists (Lah row sums)](https://oeis.org/A000262)
- [Wikipedia: Lah number](https://en.wikipedia.org/wiki/Lah_number)
-/

namespace GoldbachCircleToolkit.Lah

/-- The Lah number `L(n, k)`, counting partitions of an `n`-element set into
`k` nonempty linearly ordered blocks. -/
def lah (n k : ℕ) : ℕ :=
  match n, k with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => lah n k + (n + k + 1) * lah n (k + 1)
termination_by n + k
decreasing_by all_goals omega

@[simp] theorem lah_zero_zero : lah 0 0 = 1 := by
  simp [lah]

@[simp] theorem lah_zero_succ (k : ℕ) : lah 0 (k + 1) = 0 := by
  simp [lah]

@[simp] theorem lah_succ_zero (n : ℕ) : lah (n + 1) 0 = 0 := by
  simp [lah]

/-- The Lah recurrence
`L(n + 1, k + 1) = L(n, k) + (n + k + 1) * L(n, k + 1)`. -/
theorem lah_succ_succ (n k : ℕ) :
    lah (n + 1) (k + 1) = lah n k + (n + k + 1) * lah n (k + 1) := by
  rw [lah]

@[simp] theorem lah_one_one : lah 1 1 = 1 := by
  norm_num [lah]

@[simp] theorem lah_two_one : lah 2 1 = 2 := by
  norm_num [lah]

@[simp] theorem lah_two_two : lah 2 2 = 1 := by
  norm_num [lah]

@[simp] theorem lah_three_one : lah 3 1 = 6 := by
  norm_num [lah]

@[simp] theorem lah_three_two : lah 3 2 = 6 := by
  norm_num [lah]

@[simp] theorem lah_three_three : lah 3 3 = 1 := by
  norm_num [lah]

@[simp] theorem lah_four_two : lah 4 2 = 36 := by
  norm_num [lah]

/-- Lah numbers vanish strictly above the diagonal. -/
theorem lah_eq_zero_of_lt (n k : ℕ) (h : n < k) : lah n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => simp
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [lah_succ_succ]
          have hnk : n < k := by omega
          rw [ih k hnk, ih (k + 1) (by omega)]
          simp

/-- The diagonal Lah numbers are all `1`. -/
theorem lah_self (n : ℕ) : lah n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [lah_succ_succ n n, ih, lah_eq_zero_of_lt n (n + 1) (by omega)]
      simp

/-- Lah numbers are positive inside the support triangle `1 ≤ k ≤ n`. -/
theorem lah_pos (n k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) : 0 < lah n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [lah_succ_succ]
          by_cases hkn' : k = n
          · subst k
            rw [lah_self n]
            omega
          · have hlt : k < n := by omega
            have hpos : 0 < lah n (k + 1) :=
              ih (k + 1) (by omega) (by omega)
            have hmul : 0 < (n + k + 1) * lah n (k + 1) :=
              Nat.mul_pos (by omega) hpos
            omega

/-- The subdiagonal Lah numbers satisfy `L(n + 1, n) = (n + 1) * n`. -/
theorem lah_succ_self (n : ℕ) : lah (n + 1) n = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [lah_succ_succ (n + 1) n, ih, lah_self (n + 1)]
      ring

/-- The first column of the Lah triangle is the factorial sequence. -/
theorem lah_succ_one (n : ℕ) : lah (n + 1) 1 = Nat.factorial (n + 1) := by
  induction n with
  | zero => norm_num [lah, Nat.factorial]
  | succ n ih =>
      rw [lah_succ_succ (n + 1) 0]
      simp only [Nat.add_zero, lah_succ_zero, zero_add]
      rw [ih, Nat.factorial_succ (n + 1)]

end GoldbachCircleToolkit.Lah
