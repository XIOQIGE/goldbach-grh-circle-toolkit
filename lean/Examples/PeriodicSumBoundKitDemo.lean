import GoldbachCircleToolkit.PeriodicSumBoundKit

/-!
End-to-end demo for `PeriodicSumBoundKit`: the alternating sequence `1, -1, 1, -1, ...` has
period `2`, zero period mean and bound `1`, so every partial sum has norm at most `2`.
-/

namespace GoldbachCircleToolkitExamples.PeriodicSumBound

open GoldbachCircleToolkit.PeriodicSumBoundKit

/-- The alternating sequence `1, -1, 1, -1, ...` in `ℂ`. -/
def alt (n : ℕ) : ℂ := if n % 2 = 0 then 1 else -1

theorem alt_periodic (n : ℕ) : alt (2 + n) = alt n := by
  simp [alt]

theorem alt_period_sum : ∑ n ∈ Finset.range 2, alt n = 0 := by
  simp [alt, Finset.sum_range_succ]

/-- Every partial sum of the alternating sequence has norm at most `2`. -/
theorem alt_sum_norm_le (N : ℕ) : ‖∑ n ∈ Finset.range N, alt n‖ ≤ 2 := by
  have hb : ∀ n, ‖alt n‖ ≤ (1 : ℝ) := by
    intro n
    have h : ‖alt n‖ = 1 := by
      unfold alt
      split_ifs <;> simp
    simp [h]
  have h := periodic_sum_norm_le_mul (f := alt) (q := 2) (D := 1) (by norm_num) (by norm_num)
    alt_periodic alt_period_sum hb N
  simpa using h

end GoldbachCircleToolkitExamples.PeriodicSumBound
