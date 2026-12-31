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

import GoldbachCircleToolkit.StarNumberKit

namespace GoldbachCircleToolkitExamples.StarNumber

open GoldbachCircleToolkit.StarNumber

/-- The sixth star number is `253`. -/
theorem starNumber_six_value : starNumber 6 = 253 := by
  norm_num [starNumber]

/-- A star number is `1 + 12 * choose (n + 1) 2`. -/
theorem starNumber_choose_demo (n : ℕ) :
    starNumber n = 1 + 12 * Nat.choose (n + 1) 2 :=
  starNumber_eq_add_choose n

/-- A star number is `6 * n * (n + 1) + 1`. -/
theorem starNumber_mul_demo (n : ℕ) : starNumber n = 6 * n * (n + 1) + 1 :=
  starNumber_eq_mul n

/-- A star number satisfies `2 * starNumber n + 1 = 3 * (2 * n + 1)^2`. -/
theorem starNumber_two_mul_demo (n : ℕ) :
    2 * starNumber n + 1 = 3 * (2 * n + 1) ^ 2 :=
  two_mul_starNumber_add_one n

/-- The sum of the first `n` star numbers plus `n` is `2 * n^3`. -/
theorem starNumber_sum_demo (n : ℕ) :
    (∑ k ∈ Finset.range n, starNumber k) + n = 2 * n ^ 3 :=
  sum_starNumber_add_self n

end GoldbachCircleToolkitExamples.StarNumber
