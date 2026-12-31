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
# Heptagonal numbers

`heptagonal n = 1 + 6 + 11 + ... + (5n - 4)` is the `n`-th heptagonal number.
The module proves the recurrence and the identity
`2 * heptagonal n + 3 * n = 5 * n ^ 2`, identifies the sequence with
`n + 5 * choose n 2`, and proves strict monotonicity and the parity pattern
(a heptagonal number is odd exactly at indices congruent to 1 or 2 modulo 4).

*References:*
- [OEIS A000566: Heptagonal numbers](https://oeis.org/A000566)
- [Wikipedia: Heptagonal number](https://en.wikipedia.org/wiki/Heptagonal_number)
-/

namespace GoldbachCircleToolkit.Heptagonal

/-- The `n`-th heptagonal number, the sum of the first `n` terms of `1, 6, 11, ...`. -/
def heptagonal (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (5 * k + 1)

@[simp] theorem heptagonal_zero : heptagonal 0 = 0 := by
  simp [heptagonal]

@[simp] theorem heptagonal_one : heptagonal 1 = 1 := by
  norm_num [heptagonal]

@[simp] theorem heptagonal_two : heptagonal 2 = 7 := by
  norm_num [heptagonal]

@[simp] theorem heptagonal_three : heptagonal 3 = 18 := by
  norm_num [heptagonal]

@[simp] theorem heptagonal_four : heptagonal 4 = 34 := by
  norm_num [heptagonal]

/-- Extending the sum by the next term of `1, 6, 11, ...`. -/
theorem heptagonal_succ (n : ℕ) : heptagonal (n + 1) = heptagonal n + (5 * n + 1) := by
  unfold heptagonal
  rw [Finset.sum_range_succ]

/-- A heptagonal number satisfies `2 * heptagonal n + 3 * n = 5 * n^2`. -/
theorem two_mul_heptagonal_add_three_mul_self (n : ℕ) :
    2 * heptagonal n + 3 * n = 5 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [heptagonal_succ]
    calc
      2 * (heptagonal n + (5 * n + 1)) + 3 * (n + 1)
          = (2 * heptagonal n + 3 * n) + (10 * n + 5) := by ring
      _ = 5 * n ^ 2 + (10 * n + 5) := by rw [ih]
      _ = 5 * (n + 1) ^ 2 := by ring

private theorem choose_two_step (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- A heptagonal number is `n + 5 * choose n 2`. -/
theorem heptagonal_eq_add_choose (n : ℕ) : heptagonal n = n + 5 * Nat.choose n 2 := by
  induction n with
  | zero => simp [heptagonal, Nat.choose]
  | succ n ih =>
    rw [heptagonal_succ, ih, choose_two_step]
    ring

/-- The heptagonal numbers are strictly increasing. -/
theorem heptagonal_strictMono : StrictMono heptagonal := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [heptagonal_succ]
  omega

private theorem heptagonal_mod_two_period_four (n : ℕ) :
    heptagonal (n + 4) % 2 = heptagonal n % 2 := by
  have h4 : heptagonal (n + 4) = heptagonal n + (20 * n + 34) := by
    rw [show n + 4 = (n + 3) + 1 by omega, heptagonal_succ,
      show n + 3 = (n + 2) + 1 by omega, heptagonal_succ,
      show n + 2 = (n + 1) + 1 by omega, heptagonal_succ, heptagonal_succ]
    ring
  rw [h4]
  omega

/-- Heptagonal numbers are odd exactly at indices congruent to 1 or 2 modulo 4. -/
theorem heptagonal_mod_two (n : ℕ) :
    heptagonal n % 2 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  have hshift : ∀ q r, heptagonal (4 * q + r) % 2 = heptagonal r % 2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, heptagonal_mod_two_period_four]
      exact ih
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  rw [hdecomp, hshift]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> norm_num [heptagonal]

/-- Heptagonal numbers are odd exactly at indices 1 or 2 modulo 4. -/
theorem odd_heptagonal_iff (n : ℕ) :
    Odd (heptagonal n) ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  rw [Nat.odd_iff, heptagonal_mod_two]
  by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [h]

/-- Heptagonal numbers are even exactly at indices 0 or 3 modulo 4. -/
theorem even_heptagonal_iff (n : ℕ) :
    Even (heptagonal n) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [Nat.even_iff, heptagonal_mod_two]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  by_cases h : n % 4 = 1 ∨ n % 4 = 2
  · have h' : ¬ (n % 4 = 0 ∨ n % 4 = 3) := by omega
    simp [h, h']
  · have h' : n % 4 = 0 ∨ n % 4 = 3 := by omega
    simp [h, h']

end GoldbachCircleToolkit.Heptagonal
