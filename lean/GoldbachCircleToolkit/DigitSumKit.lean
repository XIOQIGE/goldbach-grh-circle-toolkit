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
# Digit sums in an arbitrary base

The base-`b` digit sum of `n` is the sum of the entries of `Nat.digits b n`.  This file
collects the elementary facts: the digit sum of a number below the base is the number
itself, appending `k` trailing zeros (multiplying by `b ^ k`) does not change it, it is
congruent to `n` modulo `b - 1`, it is at most `n`, and it is positive exactly for `n ≠ 0`.

These are the usual first properties of digit sums; none of them needs the base to be
prime, and none uses analysis.  `digitSum_eq_one_iff` identifies the numbers of digit sum one:
they are exactly the powers of the base.
-/

namespace GoldbachCircleToolkit.DigitSumKit

/-- The sum of the base-`b` digits of `n`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

@[simp]
theorem digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  simp [digitSum]

/-- Below the base the digit sum is the number itself. -/
theorem digitSum_lt_base {b n : ℕ} (hn : n ≠ 0) (hlt : n < b) : digitSum b n = n := by
  rw [digitSum, Nat.digits_of_lt b n hn hlt]
  simp

/-- Multiplying by `b ^ k` only appends trailing zeros to the base-`b` expansion. -/
theorem digitSum_mul_pow {b k n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    digitSum b (b ^ k * n) = digitSum b n := by
  rw [digitSum, Nat.digits_base_pow_mul hb hn]
  simp [digitSum]

/-- A number is congruent to its base-`b` digit sum modulo `b - 1`. -/
theorem digitSum_modEq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitSum b n ≡ n [MOD b - 1] := by
  by_cases h2 : b = 2
  · subst h2
    exact Nat.modEq_one
  · have hmod : b % (b - 1) = 1 := by
      have h1 : b = (b - 1) + 1 := by omega
      have h2' : 1 < b - 1 := by omega
      have e1 : b % (b - 1) = ((b - 1) + 1) % (b - 1) :=
        congrArg (fun x => x % (b - 1)) h1
      rw [e1, Nat.add_mod, Nat.mod_self, zero_add]
      simp [Nat.mod_eq_of_lt h2']
    exact (Nat.modEq_digits_sum (b - 1) b hmod n).symm

/-- The base-`b` digit sum is at most the number itself. -/
theorem digitSum_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : digitSum b n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hb1 : 1 < b := by omega
      have hdef := Nat.digits_def' hb1 hn
      rw [digitSum, hdef, List.sum_cons]
      have hq : n / b < n := Nat.div_lt_self hn (by omega)
      have hle : digitSum b (n / b) ≤ n / b := ih (n / b) hq
      simp only [digitSum] at hle
      have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
      have h1 : n / b ≤ b * (n / b) := by
        have h2 : n / b * 1 ≤ n / b * b := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_comm (n / b) b] at h2
        simpa using h2
      omega

/-- A positive number has a positive base-`b` digit sum. -/
theorem digitSum_pos {b n : ℕ} (hb : 1 < b) (hn : 0 < n) : 0 < digitSum b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdef := Nat.digits_def' hb hn
    rw [digitSum, hdef, List.sum_cons]
    rcases Nat.eq_zero_or_pos (n % b) with h | h
    · rcases Nat.eq_zero_or_pos (n / b) with hq0 | hqpos
      · have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
        rw [hq0, h] at hdiv
        simp at hdiv
        omega
      · have hqlt : n / b < n := Nat.div_lt_self hn (by omega)
        have ihq := ih (n / b) hqlt hqpos
        simp only [digitSum] at ihq
        omega
    · omega

/-- The digit sum is zero exactly at `n = 0`. -/
theorem digitSum_eq_zero_iff {b n : ℕ} (hb : 1 < b) : digitSum b n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have := digitSum_pos hb (Nat.pos_of_ne_zero hn)
    omega
  · rintro rfl
    simp

/-- The digit sum equals one exactly at the powers of the base. -/
theorem digitSum_eq_one_iff {b n : ℕ} (hb : 2 ≤ b) :
    digitSum b n = 1 ↔ ∃ k : ℕ, n = b ^ k := by
  constructor
  · intro h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · subst hn0; simp at h
      · have hb1 : 1 < b := by omega
        have hdef := Nat.digits_def' hb1 hn
        rw [digitSum, hdef, List.sum_cons] at h
        have hq : n / b < n := Nat.div_lt_self hn (by omega)
        rcases Nat.eq_zero_or_pos (n % b) with hr | hr
        · have hds : digitSum b (n / b) = 1 := by
            simp only [digitSum]; omega
          obtain ⟨k, hk⟩ := ih (n / b) hq hds
          refine ⟨k + 1, ?_⟩
          have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
          rw [hr, hk] at hdiv
          rw [pow_succ']
          exact hdiv
        · have hrem : n % b = 1 := by omega
          have hds : digitSum b (n / b) = 0 := by
            simp only [digitSum]; omega
          have hzero := (digitSum_eq_zero_iff hb1).mp hds
          refine ⟨0, ?_⟩
          have hdiv : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
          rw [hzero, hrem] at hdiv
          simpa using hdiv
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simpa using digitSum_lt_base (b := b) (n := 1) (by decide) (by omega)
    | succ k ih =>
      rw [pow_succ']
      have h := digitSum_mul_pow (b := b) (k := 1) (n := b ^ k) (by omega) (by positivity)
      rw [pow_one] at h
      rw [h, ih]

/-- The powers of the base have digit sum one. -/
theorem digitSum_pow (b k : ℕ) (hb : 2 ≤ b) : digitSum b (b ^ k) = 1 :=
  (digitSum_eq_one_iff hb).mpr ⟨k, rfl⟩

end GoldbachCircleToolkit.DigitSumKit
