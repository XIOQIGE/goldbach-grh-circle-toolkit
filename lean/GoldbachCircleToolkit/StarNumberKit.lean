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
# Star numbers

`starNumber n` is the `n`-th star number (indexed from zero), the center point
plus the layers `12, 24, ..., 12n`. The module proves the recurrence, the
descriptions `1 + 12 * choose (n + 1) 2` and `6 * n * (n + 1) + 1`, the
identity `2 * starNumber n + 1 = 3 * (2 * n + 1) ^ 2`, strict monotonicity,
oddness, and that the sum of the first `n` star numbers plus `n` is `2 * n ^ 3`.

*References:*
- [OEIS A003154: Star numbers](https://oeis.org/A003154)
- [Wikipedia: Star number](https://en.wikipedia.org/wiki/Star_number)
-/

namespace GoldbachCircleToolkit.StarNumber

/-- The `n`-th star number (indexed from zero), the center point plus `n` layers of `12, 24, ..., 12n` points. -/
def starNumber (n : ℕ) : ℕ := 1 + ∑ k ∈ Finset.range n, (12 * (k + 1))

@[simp] theorem starNumber_zero : starNumber 0 = 1 := by
  simp [starNumber]

@[simp] theorem starNumber_one : starNumber 1 = 13 := by
  norm_num [starNumber]

@[simp] theorem starNumber_two : starNumber 2 = 37 := by
  norm_num [starNumber]

@[simp] theorem starNumber_three : starNumber 3 = 73 := by
  norm_num [starNumber]

@[simp] theorem starNumber_four : starNumber 4 = 121 := by
  norm_num [starNumber]

@[simp] theorem starNumber_five : starNumber 5 = 181 := by
  norm_num [starNumber]

/-- Extending the star by a new outer layer adds `12 * (n + 1)` points. -/
theorem starNumber_succ (n : ℕ) :
    starNumber (n + 1) = starNumber n + 12 * (n + 1) := by
  unfold starNumber
  rw [Finset.sum_range_succ]
  ring

/-- A star number is `1 + 12 * choose (n + 1) 2`. -/
theorem starNumber_eq_add_choose (n : ℕ) :
    starNumber n = 1 + 12 * Nat.choose (n + 1) 2 := by
  induction n with
  | zero => norm_num [starNumber, Nat.choose]
  | succ n ih =>
    rw [starNumber_succ, ih]
    have hchoose : Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
      rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hchoose]
    ring

/-- A star number is `6 * n * (n + 1) + 1`. -/
theorem starNumber_eq_mul (n : ℕ) : starNumber n = 6 * n * (n + 1) + 1 := by
  induction n with
  | zero => simp [starNumber]
  | succ n ih =>
    rw [starNumber_succ, ih]
    ring

/-- A star number satisfies `2 * starNumber n + 1 = 3 * (2 * n + 1)^2`. -/
theorem two_mul_starNumber_add_one (n : ℕ) :
    2 * starNumber n + 1 = 3 * (2 * n + 1) ^ 2 := by
  have h : starNumber n = 6 * n * (n + 1) + 1 := starNumber_eq_mul n
  rw [h]
  ring

/-- The star numbers are strictly increasing. -/
theorem starNumber_strictMono : StrictMono starNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [starNumber_succ]
  omega

/-- Every star number is odd. -/
theorem starNumber_mod_two (n : ℕ) : starNumber n % 2 = 1 := by
  induction n with
  | zero => simp [starNumber]
  | succ n ih =>
    rw [starNumber_succ]
    omega

/-- Every star number is odd. -/
theorem odd_starNumber (n : ℕ) : Odd (starNumber n) := by
  rw [Nat.odd_iff, starNumber_mod_two]

/-- The sum of the first `n` star numbers plus `n` is `2 * n^3`. -/
theorem sum_starNumber_add_self (n : ℕ) :
    (∑ k ∈ Finset.range n, starNumber k) + n = 2 * n ^ 3 := by
  induction n with
  | zero => simp [starNumber]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hS : starNumber n = 6 * n ^ 2 + 6 * n + 1 := by
      rw [starNumber_eq_mul]
      ring
    calc
      (∑ k ∈ Finset.range n, starNumber k) + starNumber n + (n + 1)
          = ((∑ k ∈ Finset.range n, starNumber k) + n) + (starNumber n + 1) := by ring
      _ = 2 * n ^ 3 + (starNumber n + 1) := by rw [ih]
      _ = 2 * n ^ 3 + (6 * n ^ 2 + 6 * n + 2) := by rw [hS]
      _ = 2 * (n + 1) ^ 3 := by ring

end GoldbachCircleToolkit.StarNumber
