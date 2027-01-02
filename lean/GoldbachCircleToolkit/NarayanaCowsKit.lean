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
# Narayana's cows

`narayanaCows` is Narayana's cows sequence `1, 1, 1, 2, 3, 4, 6, 9, 13, ...`,
defined by `narayanaCows 0 = narayanaCows 1 = narayanaCows 2 = 1` and
`narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n`. It counts the
compositions of `n` into parts `1` and `3`.

The module records the recurrence and first values, proves positivity and
strict monotonicity from the third term on, and proves the partial-sum identity
`∑_{k < n} narayanaCows k + 1 = narayanaCows (n + 2)`.

*References:*
- [OEIS A000930: Narayana's cows sequence](https://oeis.org/A000930)
- [MathWorld: Narayana Cow Sequence](https://mathworld.wolfram.com/NarayanaCowSequence.html)
-/

namespace GoldbachCircleToolkit.NarayanaCows

/-- Narayana's cows sequence `1, 1, 1, 2, 3, 4, 6, 9, 13, ...`, with
`narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n`. -/
def narayanaCows : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaCows (n + 2) + narayanaCows n

@[simp] theorem narayanaCows_zero : narayanaCows 0 = 1 := rfl

@[simp] theorem narayanaCows_one : narayanaCows 1 = 1 := rfl

@[simp] theorem narayanaCows_two : narayanaCows 2 = 1 := rfl

/-- The recurrence `a(n + 3) = a(n + 2) + a(n)`. -/
theorem narayanaCows_add_three (n : ℕ) :
    narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n := rfl

@[simp] theorem narayanaCows_three : narayanaCows 3 = 2 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_four : narayanaCows 4 = 3 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_five : narayanaCows 5 = 4 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_six : narayanaCows 6 = 6 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_seven : narayanaCows 7 = 9 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_eight : narayanaCows 8 = 13 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_nine : narayanaCows 9 = 19 := by
  norm_num [narayanaCows]

@[simp] theorem narayanaCows_ten : narayanaCows 10 = 28 := by
  norm_num [narayanaCows]

/-- Every Narayana-cow number is positive. -/
theorem narayanaCows_pos (n : ℕ) : 0 < narayanaCows n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | n + 3 =>
          rw [narayanaCows_add_three]
          have h1 := ih (n + 2) (by omega)
          have h2 := ih n (by omega)
          omega

/-- From the third term on, the sequence strictly increases. -/
theorem narayanaCows_lt_succ (n : ℕ) :
    narayanaCows (n + 2) < narayanaCows (n + 3) := by
  rw [narayanaCows_add_three]
  have h := narayanaCows_pos n
  omega

/-- The shifted sequence `n ↦ narayanaCows (n + 2)` is strictly monotone. -/
theorem narayanaCows_strictMono_succ :
    StrictMono (fun n => narayanaCows (n + 2)) := by
  apply strictMono_nat_of_lt_succ
  exact narayanaCows_lt_succ

/-- The partial sums satisfy
`∑_{k < n} narayanaCows k + 1 = narayanaCows (n + 2)`. -/
theorem sum_narayanaCows (n : ℕ) :
    (∑ k ∈ Finset.range n, narayanaCows k) + 1 = narayanaCows (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, narayanaCows_add_three]
      omega

end GoldbachCircleToolkit.NarayanaCows
