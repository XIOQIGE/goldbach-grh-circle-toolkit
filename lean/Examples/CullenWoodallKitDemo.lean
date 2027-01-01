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

import GoldbachCircleToolkit.CullenWoodallKit

namespace GoldbachCircleToolkitExamples.CullenWoodall

open GoldbachCircleToolkit.CullenWoodall

/-- The seventh Cullen number is `449`. -/
theorem cullen_six_value : cullen 6 = 385 := by
  norm_num [cullen]

/-- The sixth Woodall number is `383`. -/
theorem woodall_five_value : woodall 5 = 383 := by
  norm_num [woodall]

/-- The Cullen recurrence. -/
theorem cullen_succ_demo (n : ℕ) :
    cullen (n + 1) = 2 * cullen n + 2 ^ (n + 1) - 1 :=
  cullen_succ n

/-- Every Cullen number is odd. -/
theorem cullen_odd_demo (n : ℕ) : Odd (cullen n) :=
  cullen_odd n

/-- The defining 2-adic description of a Cullen number. -/
theorem cullen_sub_one_demo (n : ℕ) : cullen n - 1 = n * 2 ^ n :=
  cullen_sub_one n

/-- The two sequences are shifted by two. -/
theorem cullen_woodall_relation_demo (n : ℕ) :
    cullen (n + 1) = woodall n + 2 :=
  cullen_succ_eq_woodall_add_two n

/-- The sum identity for the Cullen numbers. -/
theorem sum_cullen_demo (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), cullen k) = n * 2 ^ (n + 2) + n + 4 :=
  sum_cullen n

end GoldbachCircleToolkitExamples.CullenWoodall
