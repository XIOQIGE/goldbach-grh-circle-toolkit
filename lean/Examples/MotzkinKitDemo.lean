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

import GoldbachCircleToolkit.MotzkinKit

namespace GoldbachCircleToolkitExamples.Motzkin

open GoldbachCircleToolkit.Motzkin

/-- The twelfth Motzkin number is `5798`. -/
theorem motzkin_eleven_value : motzkin 11 = 5798 := by
  rw [motzkin_add_two_range]
  simp [Finset.sum_range_succ]

/-- The eighth Motzkin number is `323`. -/
theorem motzkin_eight_value : motzkin 8 = 323 :=
  motzkin_eight

/-- The Motzkin first-return recurrence in attached-sum form. -/
theorem motzkin_add_two_demo (n : ℕ) :
    motzkin (n + 2) = motzkin (n + 1) +
      ∑ k ∈ (Finset.range (n + 1)).attach,
        motzkin k.1 * motzkin (n - k.1) :=
  motzkin_add_two n

/-- The Motzkin first-return recurrence in range-sum form. -/
theorem motzkin_add_two_range_demo (n : ℕ) :
    motzkin (n + 2) = motzkin (n + 1) +
      ∑ k ∈ Finset.range (n + 1), motzkin k * motzkin (n - k) :=
  motzkin_add_two_range n

/-- Every Motzkin number is positive. -/
theorem motzkin_pos_demo (n : ℕ) : 0 < motzkin n :=
  motzkin_pos n

/-- Strict growth from the second term. -/
theorem motzkin_lt_succ_demo (n : ℕ) : motzkin (n + 1) < motzkin (n + 2) :=
  motzkin_lt_succ n

/-- The shifted Motzkin sequence is strictly monotone. -/
theorem motzkin_strictMono_succ_demo : StrictMono (fun n => motzkin (n + 1)) :=
  motzkin_strictMono_succ

end GoldbachCircleToolkitExamples.Motzkin
