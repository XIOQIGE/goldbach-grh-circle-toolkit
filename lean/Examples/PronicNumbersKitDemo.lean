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

import GoldbachCircleToolkit.PronicNumbersKit

namespace GoldbachCircleToolkitExamples.PronicNumbers

open GoldbachCircleToolkit.PronicNumbers

/-- The sixth pronic number is `42`. -/
theorem pronic_six_value : pronic 6 = 42 := by
  norm_num [pronic]

/-- A pronic number is twice the corresponding triangular number. -/
theorem pronic_triangular_demo (n : ℕ) :
    pronic n = 2 * GoldbachCircleToolkit.Tetrahedral.triangular n :=
  pronic_eq_two_mul_triangular n

/-- Four times a pronic number plus one is an odd square. -/
theorem pronic_four_mul_demo (n : ℕ) :
    4 * pronic n + 1 = (2 * n + 1) ^ 2 :=
  pronic_four_mul_add_one n

/-- Every pronic number is even. -/
theorem pronic_even_demo (n : ℕ) : Even (pronic n) :=
  even_pronic n

/-- The sum identity for the pronic numbers. -/
theorem pronic_sum_demo (n : ℕ) :
    3 * (∑ k ∈ Finset.range n, pronic k) + n = n ^ 3 :=
  three_mul_sum_pronic_add_self n

end GoldbachCircleToolkitExamples.PronicNumbers
