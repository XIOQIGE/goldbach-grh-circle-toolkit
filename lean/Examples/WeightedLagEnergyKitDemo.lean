import GoldbachCircleToolkit.WeightedLagEnergyKit

/-!
# A seven-point grid with the zero frequency missing

The supports have diameter 99 and 198. Their four differences have distinct
residues modulo seven, so the six nonzero tests give an energy bound with
factor 7/3. There is no hypothesis on the mean of the first input.
-/

open Finset
open scoped ComplexConjugate

namespace GoldbachCircleToolkit.Examples

open WeightedLagEnergyKit

/-- Only the nonzero frequencies enter the spectral hypothesis. -/
theorem weightedLagEnergyKitDemo (a b : ℤ → ℂ) {B : ℝ}
    (ha : ∀ i : ZMod 7, i ≠ 0 →
      ‖testSum {0, 99} a (fun x => conj (ZMod.stdAddChar (i * (x : ZMod 7))))‖ ≤ B) :
    3 * ∑ d ∈ lags {0, 99} {-99, 99}, ‖table {0, 99} {-99, 99} a b d‖ ^ 2 ≤
      B ^ 2 * (7 * ∑ y ∈ ({-99, 99} : Finset ℤ), ‖b y‖ ^ 2) := by
  let X : Finset ℤ := {0, 99}
  let Y : Finset ℤ := {-99, 99}
  have hsep : Set.InjOn (fun d : ℤ => (d : ZMod 7)) (lags X Y) := by
    rw [← card_image_iff]
    decide
  have hc : (lags X Y).card = 4 := by decide
  have h := int_lag_energy_le_off X Y a b 7 {0} hsep
    (fun i hi => ha i (by simpa using hi))
  norm_num [hc] at h
  exact h

end GoldbachCircleToolkit.Examples
