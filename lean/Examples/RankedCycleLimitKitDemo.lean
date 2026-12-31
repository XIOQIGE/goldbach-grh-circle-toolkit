/- Copyright (c) 2026 StudyingFather. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RankedCycleLimitKit

open Filter MeasureTheory Topology Equiv
open GoldbachCircleToolkit.RankedCycles

namespace GoldbachCircleToolkit.RankedCycleLimitKitDemo

/-- Convergence of the expected proportion occupied by the cycle at rank k.
Rank zero gives the largest cycle. We clip the test function on the ambient
sequence space and use the mass bound to remove clipping on both laws. -/
theorem meanCycleRankDemo (k r : ℕ) (X : ℕ → Type) [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    (p : ∀ l, Perm (X l) → ℝ)
    (hX : Tendsto (fun l => Fintype.card (X l)) atTop atTop)
    (h0 : ∀ l σ, 0 ≤ p l σ) (h1 : ∀ l, ∑ σ, p l σ = 1)
    (hm : RankBeta.MomentLower r X p)
    (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hu : Measurable U) (hp : Measurable P)
    (hs : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hc : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^(r+1)))
    (hr : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) :
    Tendsto (fun l => ∑ σ, p l σ * RankPerm.enum σ k) atTop (𝓝 (∫ θ, P θ k ∂ν)) := by
  let F := fun x : ℕ → ℝ => min |x k| 1
  have hf : Measurable F := (measurable_pi_apply k).abs.min measurable_const
  have hb (x) : |F x| ≤ 1 := by
    rw [abs_of_nonneg (by unfold F; positivity)]
    exact min_le_right _ _
  have hl (x y : ℕ → ℝ) (h : Summable (fun i => |x i-y i|)) :
      |F x-F y| ≤ ∑' i, |x i-y i| := by
    refine le_trans ?_ (h.le_tsum k (fun _ _ => abs_nonneg _))
    refine le_trans ?_ (abs_abs_sub_abs_le_abs_sub (x k) (y k))
    unfold F
    simpa [Prod.dist_eq,Real.dist_eq] using lipschitzWith_min.dist_le_mul (|x k|,1) (|y k|,1)
  have agree (x) (hx : RankBeta.Good x) : F x = x k := by
    have hupp : x k ≤ 1 := by simpa using hx.2.2 {k}
    exact (min_eq_left (by simpa [abs_of_nonneg (hx.2.1 k)] using hupp)).trans
      (abs_of_nonneg (hx.2.1 k))
  have hg (θ) : RankBeta.Good (P θ) := by
    obtain ⟨ha,e,he⟩ := hr θ
    exact RankBeta.permGood _ _ e (hs θ) ha he
  have result := RankBeta.ranked_limit r X p hX h0 h1 hm Θ ν U P hu hp hs hc hr F hf hb hl
  simpa only [fun θ => agree _ (hg θ),fun {l} (σ : Perm (X l)) => agree _ (RankPerm.good σ)]
    using result

end GoldbachCircleToolkit.RankedCycleLimitKitDemo
