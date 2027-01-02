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

import GoldbachCircleToolkit.LeonardoKit

namespace GoldbachCircleToolkitExamples.Leonardo

open GoldbachCircleToolkit.Leonardo

/-- The tenth Leonardo number is `109`. -/
theorem leonardo_nine_value : leonardo 9 = 109 := by
  norm_num [leonardo]

/-- The Leonardo recurrence. -/
theorem leonardo_add_two_demo (n : ℕ) :
    leonardo (n + 2) = leonardo (n + 1) + leonardo n + 1 :=
  leonardo_add_two n

/-- The closed form in terms of Fibonacci numbers. -/
theorem leonardo_eq_fib_demo (n : ℕ) :
    leonardo n = 2 * Nat.fib (n + 1) - 1 :=
  leonardo_eq_fib n

/-- Every Leonardo number is positive. -/
theorem leonardo_pos_demo (n : ℕ) : 0 < leonardo n :=
  leonardo_pos n

/-- Every Leonardo number is odd. -/
theorem odd_leonardo_demo (n : ℕ) : Odd (leonardo n) :=
  odd_leonardo n

/-- The shifted Leonardo sequence is strictly monotone. -/
theorem leonardo_strictMono_succ_demo :
    StrictMono (fun n => leonardo (n + 1)) :=
  leonardo_strictMono_succ

/-- The partial-sum identity for Leonardo numbers. -/
theorem sum_leonardo_demo (n : ℕ) :
    (∑ k ∈ Finset.range n, leonardo k) + n + 1 = leonardo (n + 1) :=
  sum_leonardo n

end GoldbachCircleToolkitExamples.Leonardo
