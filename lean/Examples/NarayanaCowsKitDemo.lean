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

import GoldbachCircleToolkit.NarayanaCowsKit

namespace GoldbachCircleToolkitExamples.NarayanaCows

open GoldbachCircleToolkit.NarayanaCows

/-- The twelfth Narayana-cow number is `41`. -/
theorem narayanaCows_eleven_value : narayanaCows 11 = 41 := by
  norm_num [narayanaCows]

/-- The eighth Narayana-cow number is `9`. -/
theorem narayanaCows_seven_value : narayanaCows 7 = 9 :=
  narayanaCows_seven

/-- The defining recurrence. -/
theorem narayanaCows_add_three_demo (n : ℕ) :
    narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n :=
  narayanaCows_add_three n

/-- Every term is positive. -/
theorem narayanaCows_pos_demo (n : ℕ) : 0 < narayanaCows n :=
  narayanaCows_pos n

/-- Strict growth from the third term. -/
theorem narayanaCows_lt_succ_demo (n : ℕ) :
    narayanaCows (n + 2) < narayanaCows (n + 3) :=
  narayanaCows_lt_succ n

/-- The shifted sequence is strictly monotone. -/
theorem narayanaCows_strictMono_succ_demo :
    StrictMono (fun n => narayanaCows (n + 2)) :=
  narayanaCows_strictMono_succ

/-- The partial-sum identity. -/
theorem sum_narayanaCows_demo (n : ℕ) :
    (∑ k ∈ Finset.range n, narayanaCows k) + 1 = narayanaCows (n + 2) :=
  sum_narayanaCows n

end GoldbachCircleToolkitExamples.NarayanaCows
