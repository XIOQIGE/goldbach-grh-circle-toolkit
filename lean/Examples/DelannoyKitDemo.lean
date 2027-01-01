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

import GoldbachCircleToolkit.DelannoyKit

namespace GoldbachCircleToolkitExamples.Delannoy

open GoldbachCircleToolkit.Delannoy

/-- The Delannoy number `D(2, 3)` is `25`. -/
theorem delannoy_two_three_value : delannoy 2 3 = 25 := by
  norm_num [delannoy]

/-- The Delannoy array is symmetric. -/
theorem delannoy_symmetry_demo (m n : ℕ) : delannoy m n = delannoy n m :=
  delannoy_symm m n

/-- The third row of the Delannoy array. -/
theorem delannoy_two_mul_demo (n : ℕ) : delannoy 2 n = 2 * n ^ 2 + 2 * n + 1 :=
  delannoy_two_mul n

/-- The diagonal recurrence for central Delannoy numbers. -/
theorem centralDelannoy_succ_demo (n : ℕ) :
    centralDelannoy (n + 1) = 2 * delannoy n (n + 1) + centralDelannoy n :=
  centralDelannoy_succ n

/-- Every central Delannoy number is odd. -/
theorem centralDelannoy_odd_demo (n : ℕ) : Odd (centralDelannoy n) :=
  centralDelannoy_odd n

/-- The central Delannoy numbers are strictly increasing. -/
theorem centralDelannoy_strictMono_demo : StrictMono centralDelannoy :=
  centralDelannoy_strictMono

/-- The sixth central Delannoy number is `1683`. -/
theorem centralDelannoy_five_value : centralDelannoy 5 = 1683 :=
  centralDelannoy_five

end GoldbachCircleToolkitExamples.Delannoy
