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

import GoldbachCircleToolkit.CenteredPentagonalKit

namespace GoldbachCircleToolkitExamples.CenteredPentagonal

open GoldbachCircleToolkit.CenteredPentagonal

/-- The sixth centered pentagonal number is `106`. -/
theorem centeredPentagonal_six_value : centeredPentagonal 6 = 106 := by
  norm_num [centeredPentagonal]

/-- A centered pentagonal number is `1 + 5 * choose (n + 1) 2`. -/
theorem centeredPentagonal_choose_demo (n : ℕ) :
    centeredPentagonal n = 1 + 5 * Nat.choose (n + 1) 2 :=
  centeredPentagonal_eq_add_choose n

/-- A centered pentagonal number satisfies `2 * c(n) = 5 * n^2 + 5 * n + 2`. -/
theorem centeredPentagonal_two_mul_demo (n : ℕ) :
    2 * centeredPentagonal n = 5 * n ^ 2 + 5 * n + 2 :=
  two_mul_centeredPentagonal n

/-- The relation to centered triangular numbers. -/
theorem centeredPentagonal_relation_demo (n : ℕ) :
    centeredPentagonal n =
      GoldbachCircleToolkit.CenteredTriangular.centeredTriangular n +
        2 * Nat.choose (n + 1) 2 :=
  centeredPentagonal_eq_centeredTriangular_add n

/-- The sum identity for the centered pentagonal numbers. -/
theorem centeredPentagonal_sum_demo (n : ℕ) :
    ∑ k ∈ Finset.range n, centeredPentagonal k =
      n + 5 * Nat.choose (n + 1) 3 :=
  sum_centeredPentagonal n

end GoldbachCircleToolkitExamples.CenteredPentagonal
