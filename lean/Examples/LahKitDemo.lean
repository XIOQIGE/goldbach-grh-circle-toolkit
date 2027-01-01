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

import GoldbachCircleToolkit.LahKit

namespace GoldbachCircleToolkitExamples.Lah

open GoldbachCircleToolkit.Lah

/-- The Lah number `L(5, 2)` is `240`. -/
theorem lah_five_two_value : lah 5 2 = 240 := by
  norm_num [lah]

/-- The diagonal Lah numbers are all one. -/
theorem lah_self_demo (n : ℕ) : lah n n = 1 :=
  lah_self n

/-- The first column is the factorial sequence. -/
theorem lah_succ_one_demo (n : ℕ) :
    lah (n + 1) 1 = Nat.factorial (n + 1) :=
  lah_succ_one n

/-- Lah numbers vanish above the diagonal. -/
theorem lah_eq_zero_of_lt_demo (m n : ℕ) (h : m < n) : lah m n = 0 :=
  lah_eq_zero_of_lt m n h

/-- The subdiagonal Lah numbers. -/
theorem lah_succ_self_demo (n : ℕ) : lah (n + 1) n = (n + 1) * n :=
  lah_succ_self n

/-- Lah numbers are positive inside the support triangle. -/
theorem lah_pos_demo (n k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) : 0 < lah n k :=
  lah_pos n k hk0 hkn

/-- The Lah recurrence. -/
theorem lah_succ_succ_demo (n k : ℕ) :
    lah (n + 1) (k + 1) = lah n k + (n + k + 1) * lah n (k + 1) :=
  lah_succ_succ n k

end GoldbachCircleToolkitExamples.Lah
