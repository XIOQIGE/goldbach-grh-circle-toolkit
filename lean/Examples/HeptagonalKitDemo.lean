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

import GoldbachCircleToolkit.HeptagonalKit

namespace GoldbachCircleToolkitExamples.Heptagonal

open GoldbachCircleToolkit.Heptagonal

/-- The fifth heptagonal number is `55`. -/
theorem heptagonal_five_value : heptagonal 5 = 55 := by
  norm_num [heptagonal]

/-- A heptagonal number is `n + 5 * choose n 2`. -/
theorem heptagonal_choose_demo (n : ℕ) : heptagonal n = n + 5 * Nat.choose n 2 :=
  heptagonal_eq_add_choose n

/-- A heptagonal number is odd exactly at indices 1 or 2 modulo 4. -/
theorem heptagonal_odd_demo (n : ℕ) :
    Odd (heptagonal n) ↔ n % 4 = 1 ∨ n % 4 = 2 :=
  odd_heptagonal_iff n

/-- The heptagonal recurrence. -/
theorem heptagonal_succ_demo (n : ℕ) : heptagonal (n + 1) = heptagonal n + (5 * n + 1) :=
  heptagonal_succ n

end GoldbachCircleToolkitExamples.Heptagonal
