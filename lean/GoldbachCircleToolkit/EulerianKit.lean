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
# Eulerian numbers

`eulerian n k` is the zero-indexed Eulerian number `A(n, k)`, the number of
permutations of `{1, ..., n}` with exactly `k` descents. It is defined for all
`n, k : ℕ` by `A(0, 0) = 1`, `A(n + 1, 0) = 1`, `A(0, k + 1) = 0`, and
`A(n + 1, k + 1) = (k + 2) * A(n, k + 1) + (n - k) * A(n, k)`.

The module records the first values, proves that `A(n, k) = 0` for `n ≤ k`
with `n > 0`, that `A(n, k) > 0` for `k < n`, that `A(n + 1, n) = 1`, and the
second-column identity `A(n + 2, 1) + n + 3 = 2 ^ (n + 2)`.

*References:*
- [OEIS A173018: Euler's triangle, indexed from n = 0](https://oeis.org/A173018)
- [OEIS A008292: Eulerian numbers](https://oeis.org/A008292)
- [Wikipedia: Eulerian number](https://en.wikipedia.org/wiki/Eulerian_number)
-/

namespace GoldbachCircleToolkit.Eulerian

/-- The zero-indexed Eulerian number `A(n, k)`, counting permutations of
`{1, ..., n}` with exactly `k` descents. -/
def eulerian (n k : ℕ) : ℕ :=
  match n, k with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k
termination_by n + k
decreasing_by all_goals omega

@[simp] theorem eulerian_zero_zero : eulerian 0 0 = 1 := by
  simp [eulerian]

@[simp] theorem eulerian_zero_succ (k : ℕ) : eulerian 0 (k + 1) = 0 := by
  simp [eulerian]

@[simp] theorem eulerian_succ_zero (n : ℕ) : eulerian (n + 1) 0 = 1 := by
  simp [eulerian]

/-- The Eulerian recurrence
`A(n + 1, k + 1) = (k + 2) * A(n, k + 1) + (n - k) * A(n, k)`. -/
theorem eulerian_succ_succ (n k : ℕ) :
    eulerian (n + 1) (k + 1) =
      (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by
  rw [eulerian]

@[simp] theorem eulerian_two_one : eulerian 2 1 = 1 := by
  norm_num [eulerian]

@[simp] theorem eulerian_three_one : eulerian 3 1 = 4 := by
  norm_num [eulerian]

@[simp] theorem eulerian_three_two : eulerian 3 2 = 1 := by
  norm_num [eulerian]

@[simp] theorem eulerian_four_one : eulerian 4 1 = 11 := by
  norm_num [eulerian]

@[simp] theorem eulerian_four_two : eulerian 4 2 = 11 := by
  norm_num [eulerian]

@[simp] theorem eulerian_four_three : eulerian 4 3 = 1 := by
  norm_num [eulerian]

@[simp] theorem eulerian_five_one : eulerian 5 1 = 26 := by
  norm_num [eulerian]

@[simp] theorem eulerian_five_two : eulerian 5 2 = 66 := by
  norm_num [eulerian]

/-- Eulerian numbers vanish at and above the last entry of each positive row. -/
theorem eulerian_eq_zero_of_le (n k : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    eulerian n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [eulerian_succ_succ]
          by_cases hn0 : n = 0
          · subst n
            simp
          · have hpos : 0 < n := by omega
            have hkn : n ≤ k := by omega
            rw [ih (k + 1) hpos (by omega), ih k hpos hkn]
            simp

/-- The final entry of the positive row `n + 1` is `1`. -/
theorem eulerian_succ_self (n : ℕ) : eulerian (n + 1) n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [eulerian_succ_succ (n + 1) n]
      rw [eulerian_eq_zero_of_le (n + 1) (n + 1) (by omega) (by omega), ih]
      simp

/-- Eulerian numbers are positive on the support `k < n`. -/
theorem eulerian_pos (n k : ℕ) (hk : k < n) : 0 < eulerian n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [eulerian_succ_succ]
          by_cases hkn : k + 1 < n
          · have h1 : 0 < eulerian n (k + 1) := ih (k + 1) hkn
            have h2 : 0 < eulerian n k := ih k (by omega)
            have hm1 : 0 < k + 2 := by omega
            have hm2 : 0 < n - k := by omega
            have hpos1 : 0 < (k + 2) * eulerian n (k + 1) :=
              Nat.mul_pos hm1 h1
            have hpos2 : 0 < (n - k) * eulerian n k := Nat.mul_pos hm2 h2
            omega
          · have hkn' : k + 1 = n := by omega
            subst n
            have h1 : eulerian (k + 1) (k + 1) = 0 :=
              eulerian_eq_zero_of_le (k + 1) (k + 1) (by omega) (by omega)
            have h2 : 0 < eulerian (k + 1) k := ih k (by omega)
            rw [h1]
            have hm : 0 < (k + 1) - k := by omega
            have hpos2 : 0 < ((k + 1) - k) * eulerian (k + 1) k :=
              Nat.mul_pos hm h2
            omega

private theorem eulerian_succ_one_step (m : ℕ) :
    eulerian (m + 3) 1 = 2 * eulerian (m + 2) 1 + (m + 2) := by
  rw [eulerian_succ_succ (m + 2) 0]
  simp

/-- The second-column identity `A(n + 2, 1) + n + 3 = 2 ^ (n + 2)`. -/
theorem eulerian_succ_one (n : ℕ) :
    eulerian (n + 2) 1 + n + 3 = 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num [eulerian]
  | succ n ih =>
      have hpow : (2 : ℕ) ^ (n + 3) = 2 * 2 ^ (n + 2) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
        ring
      rw [eulerian_succ_one_step n, hpow]
      omega

end GoldbachCircleToolkit.Eulerian
