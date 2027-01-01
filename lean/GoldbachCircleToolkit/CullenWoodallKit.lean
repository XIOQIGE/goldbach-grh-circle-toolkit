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

import Mathlib

/-!
# Cullen and Woodall numbers

`cullen n = n * 2 ^ n + 1` is the `n`-th Cullen number
`1, 3, 9, 25, 65, 161, ...`. The module proves its recurrence, parity, the
2-adic description `cullen n - 1 = n * 2 ^ n`, strict monotonicity, and the sum
identity `∑_{k < n + 2} cullen k = n * 2 ^ (n + 2) + n + 4`.

It also defines the companion Woodall numbers shifted to start at the first
Woodall number: `woodall n = (n + 1) * 2 ^ (n + 1) - 1`, namely
`1, 7, 23, 63, 159, 383, ...`. The two sequences satisfy
`cullen (n + 1) = woodall n + 2`. The Woodall numbers are shown to be odd,
strictly increasing, and to satisfy `woodall n + 1 = (n + 1) * 2 ^ (n + 1)`,
so `2 ^ (n + 1)` divides `woodall n + 1`.

*References:*
- [OEIS A002064: Cullen numbers](https://oeis.org/A002064)
- [OEIS A003261: Woodall numbers](https://oeis.org/A003261)
- [Wikipedia: Cullen number](https://en.wikipedia.org/wiki/Cullen_number)
- [Wikipedia: Woodall number](https://en.wikipedia.org/wiki/Woodall_number)
-/

namespace GoldbachCircleToolkit.CullenWoodall

/-- The `n`-th Cullen number `n * 2 ^ n + 1` (indexed from zero). -/
def cullen (n : ℕ) : ℕ := n * 2 ^ n + 1

/-- The `n`-th Woodall number `(n + 1) * 2 ^ (n + 1) - 1`, indexed so that
`woodall 0 = 1` is the first Woodall number. -/
def woodall (n : ℕ) : ℕ := (n + 1) * 2 ^ (n + 1) - 1

@[simp] theorem cullen_zero : cullen 0 = 1 := by
  norm_num [cullen]

@[simp] theorem cullen_one : cullen 1 = 3 := by
  norm_num [cullen]

@[simp] theorem cullen_two : cullen 2 = 9 := by
  norm_num [cullen]

@[simp] theorem cullen_three : cullen 3 = 25 := by
  norm_num [cullen]

@[simp] theorem cullen_four : cullen 4 = 65 := by
  norm_num [cullen]

@[simp] theorem cullen_five : cullen 5 = 161 := by
  norm_num [cullen]

@[simp] theorem woodall_zero : woodall 0 = 1 := by
  norm_num [woodall]

@[simp] theorem woodall_one : woodall 1 = 7 := by
  norm_num [woodall]

@[simp] theorem woodall_two : woodall 2 = 23 := by
  norm_num [woodall]

@[simp] theorem woodall_three : woodall 3 = 63 := by
  norm_num [woodall]

@[simp] theorem woodall_four : woodall 4 = 159 := by
  norm_num [woodall]

@[simp] theorem woodall_five : woodall 5 = 383 := by
  norm_num [woodall]

/-- The shifted sequences satisfy `cullen (n + 1) = woodall n + 2`. -/
theorem cullen_succ_eq_woodall_add_two (n : ℕ) :
    cullen (n + 1) = woodall n + 2 := by
  unfold cullen woodall
  have hpos : 0 < (n + 1) * 2 ^ (n + 1) :=
    Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos _)
  omega

/-- The Cullen recurrence `cullen (n + 1) = 2 * cullen n + 2 ^ (n + 1) - 1`. -/
theorem cullen_succ (n : ℕ) :
    cullen (n + 1) = 2 * cullen n + 2 ^ (n + 1) - 1 := by
  have h : cullen (n + 1) + 1 = 2 * cullen n + 2 ^ (n + 1) := by
    unfold cullen
    have hpow : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by
      rw [pow_succ]
      ring
    rw [hpow]
    ring
  omega

/-- The Woodall recurrence `woodall (n + 1) = 2 * woodall n + 2 ^ (n + 2) + 1`. -/
theorem woodall_succ (n : ℕ) :
    woodall (n + 1) = 2 * woodall n + 2 ^ (n + 2) + 1 := by
  have h : woodall (n + 1) + 1 = 2 * woodall n + 2 ^ (n + 2) + 2 := by
    unfold woodall
    have hpow : (2 : ℕ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
      rw [pow_succ]
      ring
    rw [hpow]
    have hL : (n + 1 + 1) * (2 * 2 ^ (n + 1)) =
        2 * ((n + 1) * 2 ^ (n + 1)) + 2 * 2 ^ (n + 1) := by
      ring
    rw [hL]
    have hpos : 0 < (n + 1) * 2 ^ (n + 1) :=
      Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos _)
    omega
  omega

/-- Every Cullen number is odd. -/
theorem cullen_odd (n : ℕ) : Odd (cullen n) := by
  cases n with
  | zero => norm_num [cullen]
  | succ m =>
    unfold cullen
    have h : (m + 1) * 2 ^ (m + 1) + 1 = 2 * ((m + 1) * 2 ^ m) + 1 := by
      rw [pow_succ]
      ring
    rw [h]
    exact (even_two_mul _).add_one

/-- Every Woodall number is odd. -/
theorem woodall_odd (n : ℕ) : Odd (woodall n) := by
  unfold woodall
  have h : (n + 1) * 2 ^ (n + 1) - 1 = 2 * ((n + 1) * 2 ^ n - 1) + 1 := by
    have hpos : 0 < (n + 1) * 2 ^ n :=
      Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos _)
    rw [show (n + 1) * 2 ^ (n + 1) = 2 * ((n + 1) * 2 ^ n) by
      rw [pow_succ]
      ring]
    omega
  rw [h]
  exact odd_two_mul_add_one _

/-- The defining 2-adic description of a Cullen number. -/
theorem cullen_sub_one (n : ℕ) : cullen n - 1 = n * 2 ^ n := by
  unfold cullen
  exact Nat.add_sub_cancel (n * 2 ^ n) 1

/-- The defining shifted 2-adic description of a Woodall number. -/
theorem woodall_add_one (n : ℕ) : woodall n + 1 = (n + 1) * 2 ^ (n + 1) := by
  unfold woodall
  have hpos : 0 < (n + 1) * 2 ^ (n + 1) :=
    Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos _)
  omega

/-- The `n`-th Cullen number is one more than a multiple of `2 ^ n`. -/
theorem two_pow_dvd_cullen_sub_one (n : ℕ) : 2 ^ n ∣ cullen n - 1 := by
  rw [cullen_sub_one]
  exact ⟨n, by ring⟩

/-- The `n`-th Woodall number is one less than a multiple of `2 ^ (n + 1)`. -/
theorem two_pow_succ_dvd_woodall_add_one (n : ℕ) :
    2 ^ (n + 1) ∣ woodall n + 1 := by
  rw [woodall_add_one]
  exact ⟨n + 1, by ring⟩

private theorem self_mul_two_pow_lt_succ (n : ℕ) :
    n * 2 ^ n < (n + 1) * 2 ^ (n + 1) := by
  have hle : n * 2 ^ n ≤ (n + 1) * 2 ^ n :=
    Nat.mul_le_mul_right (2 ^ n) (Nat.le_succ n)
  have hpow : (2 : ℕ) ^ n < 2 ^ (n + 1) :=
    Nat.pow_lt_pow_right (by norm_num : (1 : ℕ) < 2) (Nat.lt_succ_self n)
  have hlt : (n + 1) * 2 ^ n < (n + 1) * 2 ^ (n + 1) :=
    Nat.mul_lt_mul_of_pos_left hpow (Nat.succ_pos n)
  exact lt_of_le_of_lt hle hlt

/-- The Cullen numbers are strictly increasing. -/
theorem cullen_strictMono : StrictMono cullen := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := self_mul_two_pow_lt_succ n
  unfold cullen
  omega

/-- The shifted Woodall numbers are strictly increasing. -/
theorem woodall_strictMono : StrictMono woodall := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := self_mul_two_pow_lt_succ (n + 1)
  have hpos : 0 < (n + 1) * 2 ^ (n + 1) :=
    Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos _)
  unfold woodall
  omega

/-- The sum of the first `n + 2` Cullen numbers is
`n * 2 ^ (n + 2) + n + 4`. -/
theorem sum_cullen (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), cullen k) = n * 2 ^ (n + 2) + n + 4 := by
  induction n with
  | zero => norm_num [cullen]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ]
    rw [ih]
    unfold cullen
    rw [pow_succ (2 : ℕ) (n + 2)]
    ring

end GoldbachCircleToolkit.CullenWoodall
