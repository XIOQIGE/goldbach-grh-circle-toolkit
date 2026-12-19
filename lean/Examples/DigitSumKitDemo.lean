import GoldbachCircleToolkit.DigitSumKit

/-!
End-to-end demo for `DigitSumKit`: concrete digit sums in bases 2 and 10, the congruence
modulo `b - 1`, trailing zeros, and the bound by the number itself.
-/

namespace GoldbachCircleToolkitExamples.DigitSum

open GoldbachCircleToolkit.DigitSumKit

/-- $1234 = 1 + 2 + 3 + 4$ in base $10$. -/
theorem digitSum_base10 : digitSum 10 1234 = 10 := by native_decide

/-- $255$ has eight ones in binary. -/
theorem digitSum_base2 : digitSum 2 255 = 8 := by native_decide

/-- Trailing zeros do not change the digit sum: $5 \cdot 10^3 = 5000$ has digit sum $5$. -/
theorem digitSum_trailing_zeros : digitSum 10 (10 ^ 3 * 5) = 5 := by native_decide

/-- The digit sum is congruent to the number modulo $b - 1$. -/
theorem digitSum_mod_nine : digitSum 10 1234 ≡ 1234 [MOD 9] :=
  digitSum_modEq (by decide) 1234

/-- The digit sum never exceeds the number. -/
theorem digitSum_le_1234 : digitSum 10 1234 ≤ 1234 :=
  digitSum_le (by decide) 1234

end GoldbachCircleToolkitExamples.DigitSum
