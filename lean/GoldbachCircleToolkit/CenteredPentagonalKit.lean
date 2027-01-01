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
import GoldbachCircleToolkit.CenteredTriangularKit

/-!
# Centered pentagonal numbers

`centeredPentagonal n = 1 + 5 + 10 + ... + 5n` is the `n`-th centered
pentagonal number. The module proves the layer recurrence, the descriptions
`1 + 5 * choose (n + 1) 2` and `2 * centeredPentagonal n = 5 * n ^ 2 + 5 * n + 2`,
strict monotonicity, the relation to centered triangular numbers, and the sum
identity `∑ k ∈ Finset.range n, centeredPentagonal k = n + 5 * choose (n + 1) 3`.
The parity pattern follows from the relation and the parity lemmas in
`CenteredTriangularKit`; no duplicate parity theorem is stated here.

*References:*
- [OEIS A005891: Centered pentagonal numbers](https://oeis.org/A005891)
- [Wikipedia: Centered polygonal number](https://en.wikipedia.org/wiki/Centered_polygonal_number)
-/

namespace GoldbachCircleToolkit.CenteredPentagonal

/-- The `n`-th centered pentagonal number (indexed from zero), the center point plus the layers `5, 10, ..., 5n`. -/
def centeredPentagonal (n : ℕ) : ℕ := 1 + ∑ k ∈ Finset.range n, (5 * (k + 1))

@[simp] theorem centeredPentagonal_zero : centeredPentagonal 0 = 1 := by
  simp [centeredPentagonal]

@[simp] theorem centeredPentagonal_one : centeredPentagonal 1 = 6 := by
  norm_num [centeredPentagonal]

@[simp] theorem centeredPentagonal_two : centeredPentagonal 2 = 16 := by
  norm_num [centeredPentagonal]

@[simp] theorem centeredPentagonal_three : centeredPentagonal 3 = 31 := by
  norm_num [centeredPentagonal]

@[simp] theorem centeredPentagonal_four : centeredPentagonal 4 = 51 := by
  norm_num [centeredPentagonal]

@[simp] theorem centeredPentagonal_five : centeredPentagonal 5 = 76 := by
  norm_num [centeredPentagonal]

/-- Extending the centered pentagon by a new outer layer adds `5 * (n + 1)` points. -/
theorem centeredPentagonal_succ (n : ℕ) :
    centeredPentagonal (n + 1) = centeredPentagonal n + 5 * (n + 1) := by
  unfold centeredPentagonal
  rw [Finset.sum_range_succ]
  ring

/-- A centered pentagonal number is `1 + 5 * choose (n + 1) 2`. -/
theorem centeredPentagonal_eq_add_choose (n : ℕ) :
    centeredPentagonal n = 1 + 5 * Nat.choose (n + 1) 2 := by
  induction n with
  | zero => norm_num [centeredPentagonal, Nat.choose]
  | succ n ih =>
    rw [centeredPentagonal_succ, ih]
    have hchoose : Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
      rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hchoose]
    ring

/-- A centered pentagonal number satisfies `2 * c(n) = 5 * n^2 + 5 * n + 2`. -/
theorem two_mul_centeredPentagonal (n : ℕ) :
    2 * centeredPentagonal n = 5 * n ^ 2 + 5 * n + 2 := by
  induction n with
  | zero => simp [centeredPentagonal]
  | succ n ih =>
    rw [centeredPentagonal_succ]
    calc
      2 * (centeredPentagonal n + 5 * (n + 1))
          = (2 * centeredPentagonal n) + (10 * n + 10) := by ring
      _ = (5 * n ^ 2 + 5 * n + 2) + (10 * n + 10) := by rw [ih]
      _ = 5 * (n + 1) ^ 2 + 5 * (n + 1) + 2 := by ring

/-- The centered pentagonal numbers are strictly increasing. -/
theorem centeredPentagonal_strictMono : StrictMono centeredPentagonal := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [centeredPentagonal_succ]
  omega

/-- A centered pentagonal number is the corresponding centered triangular number
plus twice the `(n + 1)`-st triangular number. -/
theorem centeredPentagonal_eq_centeredTriangular_add (n : ℕ) :
    centeredPentagonal n =
      CenteredTriangular.centeredTriangular n + 2 * Nat.choose (n + 1) 2 := by
  rw [centeredPentagonal_eq_add_choose,
    CenteredTriangular.centeredTriangular_eq_add_choose]
  ring

/-- The sum of the first `n` centered pentagonal numbers is
`n + 5 * choose (n + 1) 3`. -/
theorem sum_centeredPentagonal (n : ℕ) :
    ∑ k ∈ Finset.range n, centeredPentagonal k =
      n + 5 * Nat.choose (n + 1) 3 := by
  induction n with
  | zero =>
      rw [Finset.sum_range_zero]
      have h : Nat.choose 1 3 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
      simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, centeredPentagonal_eq_add_choose]
    have hchoose : Nat.choose (n + 1 + 1) 3 =
        Nat.choose (n + 1) 2 + Nat.choose (n + 1) 3 := by
      rw [show 3 = 2 + 1 by norm_num, Nat.choose_succ_succ]
    rw [hchoose]
    ring

end GoldbachCircleToolkit.CenteredPentagonal
