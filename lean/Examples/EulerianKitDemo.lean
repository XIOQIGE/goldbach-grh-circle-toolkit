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

import GoldbachCircleToolkit.EulerianKit

namespace GoldbachCircleToolkitExamples.Eulerian

open GoldbachCircleToolkit.Eulerian

/-- The Eulerian number `A(6, 2)` is `302`. -/
theorem eulerian_six_two_value : eulerian 6 2 = 302 := by
  norm_num [eulerian]

/-- The Eulerian number `A(5, 3)` is `26`. -/
theorem eulerian_five_three_value : eulerian 5 3 = 26 := by
  norm_num [eulerian]

/-- The final entry of each positive row is one. -/
theorem eulerian_succ_self_demo (n : ℕ) : eulerian (n + 1) n = 1 :=
  eulerian_succ_self n

/-- Eulerian numbers vanish at and above the last entry. -/
theorem eulerian_eq_zero_of_le_demo (n k : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    eulerian n k = 0 :=
  eulerian_eq_zero_of_le n k hn hk

/-- Eulerian numbers are positive on the support. -/
theorem eulerian_pos_demo (n k : ℕ) (hk : k < n) : 0 < eulerian n k :=
  eulerian_pos n k hk

/-- The second-column identity. -/
theorem eulerian_succ_one_demo (n : ℕ) :
    eulerian (n + 2) 1 + n + 3 = 2 ^ (n + 2) :=
  eulerian_succ_one n

/-- The Eulerian recurrence. -/
theorem eulerian_succ_succ_demo (n k : ℕ) :
    eulerian (n + 1) (k + 1) =
      (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k :=
  eulerian_succ_succ n k

end GoldbachCircleToolkitExamples.Eulerian
