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
# Leonardo numbers

`leonardo` is the Leonardo sequence `1, 1, 3, 5, 9, 15, 25, 41, ...`, defined
by `leonardo 0 = 1`, `leonardo 1 = 1`, and
`leonardo (n + 2) = leonardo (n + 1) + leonardo n + 1`.

The module proves the recurrence, the closed form
`leonardo n + 1 = 2 * Nat.fib (n + 1)`, positivity, oddness of every term,
strict monotonicity from the second term on, and the sum identity
`∑_{k < n} leonardo k + n + 1 = leonardo (n + 1)`.

*References:*
- [OEIS A001595: Leonardo numbers](https://oeis.org/A001595)
- [Wikipedia: Leonardo number](https://en.wikipedia.org/wiki/Leonardo_number)
-/

namespace GoldbachCircleToolkit.Leonardo

/-- The Leonardo numbers `1, 1, 3, 5, 9, 15, 25, 41, ...`, with
`leonardo (n + 2) = leonardo (n + 1) + leonardo n + 1`. -/
def leonardo : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => leonardo (n + 1) + leonardo n + 1

@[simp] theorem leonardo_zero : leonardo 0 = 1 := rfl

@[simp] theorem leonardo_one : leonardo 1 = 1 := rfl

/-- The Leonardo recurrence. -/
theorem leonardo_add_two (n : ℕ) :
    leonardo (n + 2) = leonardo (n + 1) + leonardo n + 1 := rfl

@[simp] theorem leonardo_two : leonardo 2 = 3 := by
  norm_num [leonardo]

@[simp] theorem leonardo_three : leonardo 3 = 5 := by
  norm_num [leonardo]

@[simp] theorem leonardo_four : leonardo 4 = 9 := by
  norm_num [leonardo]

@[simp] theorem leonardo_five : leonardo 5 = 15 := by
  norm_num [leonardo]

@[simp] theorem leonardo_six : leonardo 6 = 25 := by
  norm_num [leonardo]

@[simp] theorem leonardo_seven : leonardo 7 = 41 := by
  norm_num [leonardo]

@[simp] theorem leonardo_eight : leonardo 8 = 67 := by
  norm_num [leonardo]

/-- The closed form `leonardo n + 1 = 2 * fib (n + 1)` in terms of the
Fibonacci numbers. -/
theorem leonardo_add_one (n : ℕ) :
    leonardo n + 1 = 2 * Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => norm_num [leonardo]
      | 1 => norm_num [leonardo]
      | n + 2 =>
          have h1 := ih (n + 1) (by omega)
          have h2 := ih n (by omega)
          rw [leonardo_add_two, Nat.fib_add_two]
          omega

/-- The closed form `leonardo n = 2 * fib (n + 1) - 1`. -/
theorem leonardo_eq_fib (n : ℕ) :
    leonardo n = 2 * Nat.fib (n + 1) - 1 := by
  have h := leonardo_add_one n
  omega

/-- Every Leonardo number is positive. -/
theorem leonardo_pos (n : ℕ) : 0 < leonardo n := by
  have h := leonardo_add_one n
  have hf : 0 < Nat.fib (n + 1) := by simp
  omega

/-- Every Leonardo number is odd. -/
theorem odd_leonardo (n : ℕ) : Odd (leonardo n) := by
  have h := leonardo_eq_fib n
  have hf : 0 < Nat.fib (n + 1) := by simp
  rw [h]
  exact ⟨Nat.fib (n + 1) - 1, by omega⟩

/-- From the second term on, the Leonardo numbers strictly increase. -/
theorem leonardo_lt_succ (n : ℕ) : leonardo (n + 1) < leonardo (n + 2) := by
  rw [leonardo_add_two n]
  omega

/-- The shifted Leonardo sequence `n ↦ leonardo (n + 1)` is strictly monotone. -/
theorem leonardo_strictMono_succ : StrictMono (fun n => leonardo (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  exact leonardo_lt_succ

/-- The partial sums of the Leonardo numbers satisfy
`∑_{k < n} leonardo k + n + 1 = leonardo (n + 1)`. -/
theorem sum_leonardo (n : ℕ) :
    (∑ k ∈ Finset.range n, leonardo k) + n + 1 = leonardo (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, leonardo_add_two]
      omega

end GoldbachCircleToolkit.Leonardo
