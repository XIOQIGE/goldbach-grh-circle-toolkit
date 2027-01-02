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
# Motzkin numbers

`motzkin` is the Motzkin sequence `1, 1, 2, 4, 9, 21, 51, 127, ...`, where
`motzkin n` counts Motzkin paths of length `n`: lattice paths with steps
`(1, 1)`, `(1, -1)` and `(1, 0)` that never go below the horizontal axis.
The module defines the sequence by the first-return recurrence

`motzkin 0 = 1`, `motzkin 1 = 1`, and
`motzkin (n + 2) = motzkin (n + 1) + ∑ k ∈ Finset.range (n + 1), motzkin k * motzkin (n - k)`.

It records the first values, proves positivity, strict growth from the second
term on, and strict monotonicity of the shifted sequence `n ↦ motzkin (n + 1)`.

*References:*
- [OEIS A001006: Motzkin numbers](https://oeis.org/A001006)
- [Wikipedia: Motzkin number](https://en.wikipedia.org/wiki/Motzkin_number)
-/

namespace GoldbachCircleToolkit.Motzkin

/-- The Motzkin numbers, defined by `motzkin 0 = motzkin 1 = 1` and the
first-return recurrence
`motzkin (n + 2) = motzkin (n + 1) + ∑_{k ≤ n} motzkin k * motzkin (n - k)`. -/
def motzkin : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
      motzkin (n + 1) +
        ∑ k ∈ (Finset.range (n + 1)).attach,
          motzkin k.1 * motzkin (n - k.1)
termination_by n => n
decreasing_by
  all_goals
    first
      | omega
      | (have hk : k.1 < n + 1 := Finset.mem_range.mp k.2; omega)

@[simp] theorem motzkin_zero : motzkin 0 = 1 := by
  simp [motzkin]

@[simp] theorem motzkin_one : motzkin 1 = 1 := by
  simp [motzkin]

/-- The Motzkin first-return recurrence in attached-sum form. -/
theorem motzkin_add_two (n : ℕ) :
    motzkin (n + 2) = motzkin (n + 1) +
      ∑ k ∈ (Finset.range (n + 1)).attach,
        motzkin k.1 * motzkin (n - k.1) := by
  rw [motzkin]

/-- The Motzkin first-return recurrence in range-sum form. -/
theorem motzkin_add_two_range (n : ℕ) :
    motzkin (n + 2) = motzkin (n + 1) +
      ∑ k ∈ Finset.range (n + 1), motzkin k * motzkin (n - k) := by
  rw [motzkin_add_two]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k => motzkin k * motzkin (n - k))

@[simp] theorem motzkin_two : motzkin 2 = 2 := by
  rw [motzkin_add_two_range]
  simp

@[simp] theorem motzkin_three : motzkin 3 = 4 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_four : motzkin 4 = 9 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_five : motzkin 5 = 21 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_six : motzkin 6 = 51 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_seven : motzkin 7 = 127 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_eight : motzkin 8 = 323 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_nine : motzkin 9 = 835 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

@[simp] theorem motzkin_ten : motzkin 10 = 2188 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

/-- Every Motzkin number is positive. -/
theorem motzkin_pos (n : ℕ) : 0 < motzkin n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
          rw [motzkin_add_two]
          have h := ih (n + 1) (by omega)
          omega

/-- The Motzkin numbers strictly increase from the second term on. -/
theorem motzkin_lt_succ (n : ℕ) : motzkin (n + 1) < motzkin (n + 2) := by
  rw [motzkin_add_two]
  have hmem : (⟨0, by simp⟩ : {x // x ∈ Finset.range (n + 1)}) ∈
      (Finset.range (n + 1)).attach := by
    simp
  have hpos : 0 < motzkin (0 : ℕ) * motzkin (n - 0) := by
    simpa using motzkin_pos n
  have hle : motzkin (0 : ℕ) * motzkin (n - 0) ≤
      ∑ k ∈ (Finset.range (n + 1)).attach,
        motzkin k.1 * motzkin (n - k.1) := by
    simpa using Finset.single_le_sum (f := fun k :
        {x // x ∈ Finset.range (n + 1)} => motzkin k.1 * motzkin (n - k.1))
      (fun _ _ => Nat.zero_le _) hmem
  omega

/-- The shifted Motzkin sequence `n ↦ motzkin (n + 1)` is strictly monotone. -/
theorem motzkin_strictMono_succ : StrictMono (fun n => motzkin (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  exact motzkin_lt_succ

end GoldbachCircleToolkit.Motzkin
