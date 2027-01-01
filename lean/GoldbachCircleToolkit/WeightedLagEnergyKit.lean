import Mathlib

/-!
# Weighted Fourier bounds for directed differences

For sparse supports in an additive group, `lag_energy_le` controls a weighted
difference table from finitely many tests on its left factor. A row sum of
the Gram error on the actual differences accounts for imperfect orthogonality.
`lag_energy_le_of_orthogonal` gives the sharp factor for exact samples.
`int_lag_energy_le_off` also allows a subset of the cyclic grid to be missing.

Original standalone formalization by allezgavin with OpenAI GPT-6.3 Astra
and Codex. The motivation is the author's published finite Fourier estimates
for signed shifts. This file uses only Mathlib.
-/

open Finset
open scoped ComplexConjugate

namespace GoldbachCircleToolkit.WeightedLagEnergyKit

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]

/-- The transform on a finite support, with the phase supplied by the caller. -/
def testSum (S : Finset G) (a ψ : G → ℂ) : ℂ :=
  ∑ x ∈ S, a x * ψ x

/-- All attainable directed lags, with repeated differences counted once. -/
def lags (X Y : Finset G) : Finset G :=
  (X ×ˢ Y).image fun p => p.2 - p.1

/-- Accumulated products in a single lag. Conjugate the first input at
the call site for the usual sesquilinear correlation. -/
def table (X Y : Finset G) (a b : G → ℂ) (d : G) : ℂ :=
  ∑ p ∈ X ×ˢ Y with p.2 - p.1 = d, a p.1 * b p.2

/-- Grouping by actual differences preserves the product of the two tests. -/
theorem testSum_table (X Y : Finset G) (a b ψ : G → ℂ)
    (hψ : ∀ y x, ψ (y - x) = ψ y * conj (ψ x)) :
    testSum (lags X Y) (table X Y a b) ψ =
      testSum X a (fun x => conj (ψ x)) * testSum Y b ψ := by
  have hm : ∀ p ∈ X ×ˢ Y, p.2 - p.1 ∈ lags X Y :=
    fun _ hp => mem_image_of_mem _ hp
  unfold testSum table
  simp_rw [sum_mul]
  rw [← show (∑ p ∈ X ×ˢ Y, a p.1 * b p.2 * ψ (p.2 - p.1)) =
      ∑ d ∈ lags X Y, ∑ p ∈ X ×ˢ Y with p.2 - p.1 = d,
        a p.1 * b p.2 * ψ d from by
    rw [← sum_fiberwise_of_maps_to (g := fun p : G × G => p.2 - p.1) hm
      (fun p => a p.1 * b p.2 * ψ (p.2 - p.1))]
    refine sum_congr rfl fun d _ => sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]]
  rw [sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  dsimp
  rw [hψ]
  ring

/-- The kernel of the sampled Gram matrix minus a scalar diagonal. -/
def defect (I : Finset ι) (w : ι → ℝ) (χ : ι → G → ℂ) (c : ℝ) (d : G) : ℂ :=
  (∑ i ∈ I, (w i : ℂ) * χ i d) - if d = 0 then (c : ℂ) else 0

variable {I : Finset ι} {w : ι → ℝ} {χ : ι → G → ℂ} {c η : ℝ}

private theorem norm_defect_swap
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x))
    (x y : G) :
    ‖defect I w χ c (y - x)‖ = ‖defect I w χ c (x - y)‖ := by
  rw [← Complex.norm_conj (defect I w χ c (x - y))]
  unfold defect
  rw [map_sub, map_sum, apply_ite (conj : ℂ → ℂ), map_zero, Complex.conj_ofReal]
  simp only [sub_eq_zero, eq_comm (a := y)]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [hχ i hi, hχ i hi, map_mul, Complex.conj_ofReal, map_mul, starRingEnd_self_apply,
    mul_comm (χ i y)]

private theorem expand (S : Finset G) (a : G → ℂ)
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x)) :
    ((∑ i ∈ I, w i * ‖testSum S a (χ i)‖ ^ 2 : ℝ) : ℂ) -
        ((c * ∑ x ∈ S, ‖a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, a x * conj (a y) * defect I w χ c (x - y) := by
  have hi (i : ι) (hi : i ∈ I) :
      ((w i * ‖testSum S a (χ i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ S, ∑ y ∈ S, a x * conj (a y) * ((w i : ℂ) * χ i (x - y)) := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      testSum, map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, hχ i hi]
    ring
  rw [Complex.ofReal_sum, sum_congr rfl hi, sum_comm, Complex.ofReal_mul,
    Complex.ofReal_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  simp only [defect, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_eq_single_of_mem x hx]
  · rw [sub_self, ite_eq_left rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  · intro y _ hy
    simp [sub_eq_zero, Ne.symm hy]

private theorem row_estimate (S : Finset G) (a : G → ℂ)
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x))
    (hrow : ∀ x ∈ S, ∑ y ∈ S, ‖defect I w χ c (x - y)‖ ≤ η) :
    ∑ x ∈ S, ∑ y ∈ S, ‖a x‖ * ‖a y‖ * ‖defect I w χ c (x - y)‖ ≤
      η * ∑ x ∈ S, ‖a x‖ ^ 2 := by
  let F (x y : G) := ‖a x‖ ^ 2 * ‖defect I w χ c (x - y)‖
  have hF : (∑ x ∈ S, ∑ y ∈ S, F x y) ≤ η * ∑ x ∈ S, ‖a x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    unfold F
    rw [← mul_sum, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
  have he : (∑ x ∈ S, ∑ y ∈ S, F y x) = ∑ x ∈ S, ∑ y ∈ S, F x y := sum_comm
  apply le_trans _ hF
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul (∑ x ∈ S, ∑ y ∈ S, F x y)]
  conv_rhs => rhs; rw [← he]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold F
  rw [norm_defect_swap hχ x y, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a x‖ - ‖a y‖)])
    (norm_nonneg _)

/-- A uniform bound on the absolute Gram row sums controls the deviation
from the scaled Parseval identity. The test weights may have either sign. -/
theorem abs_energy_sub_le (S : Finset G) (a : G → ℂ)
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x))
    (hrow : ∀ x ∈ S, ∑ y ∈ S, ‖defect I w χ c (x - y)‖ ≤ η) :
    |(∑ i ∈ I, w i * ‖testSum S a (χ i)‖ ^ 2) - c * ∑ x ∈ S, ‖a x‖ ^ 2| ≤
      η * ∑ x ∈ S, ‖a x‖ ^ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, expand S a hχ]
  refine (norm_sum_le _ _).trans (le_trans ?_ (row_estimate S a hχ hrow))
  refine sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, le_refl]

private theorem rows_translate {X Y : Finset G} (hx : X.Nonempty)
    (hrow : ∀ d ∈ lags X Y, ∑ e ∈ lags X Y, ‖defect I w χ c (d - e)‖ ≤ η) :
    ∀ y ∈ Y, ∑ z ∈ Y, ‖defect I w χ c (y - z)‖ ≤ η := by
  obtain ⟨x,hx⟩ := hx
  have sub : Y.image (fun z => z - x) ⊆ lags X Y := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨(x,z), mem_product.mpr ⟨hx,hz⟩, rfl⟩
  intro y hy
  have h := hrow (y - x) (sub (mem_image_of_mem (fun z => z - x) hy))
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub
    (f := fun e => ‖defect I w χ c (y - x - e)‖) (fun _ _ _ => norm_nonneg _)).trans h)
  rw [sum_image (by intro u _ v _ he; exact sub_left_injective he)]
  simp only [sub_sub_sub_cancel_right, le_refl]

/-- Discard a set of tests `T` when estimating the left factor.
The price is its total weight times the number of distinct differences.
Only the phases of the discarded tests need a separate norm bound. -/
theorem lag_energy_le_off (T : Finset ι) (X Y : Finset G) (a b : G → ℂ) {B : ℝ}
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hrow : ∀ d ∈ lags X Y, ∑ e ∈ lags X Y, ‖defect I w χ c (d - e)‖ ≤ η)
    (hT : T ⊆ I) (hunit : ∀ i ∈ T, ∀ d : G, ‖χ i d‖ ≤ 1)
    (ha : ∀ i ∈ I, i ∉ T → ‖testSum X a (fun x => conj (χ i x))‖ ≤ B) :
    (c - η - (∑ i ∈ T, w i) * (lags X Y).card) * ∑ d ∈ lags X Y, ‖table X Y a b d‖ ^ 2 ≤
      B ^ 2 * ((c + η) * ∑ y ∈ Y, ‖b y‖ ^ 2) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hx
  · simp only [lags, empty_product, image_empty, sum_empty, mul_zero]
    positivity
  have hD := (abs_le.mp (abs_energy_sub_le _ (table X Y a b) hχ hrow)).1
  have hY := (abs_le.mp (abs_energy_sub_le _ b hχ (rows_translate hx hrow))).2
  let D := lags X Y
  let R := table X Y a b
  let q (i : ι) := w i * ‖testSum D R (χ i)‖ ^ 2
  have miss : (∑ i ∈ T, q i) ≤
      ((∑ i ∈ T, w i) * D.card) * ∑ d ∈ D, ‖R d‖ ^ 2 := by
    rw [mul_assoc, sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i (hT hi))
    refine le_trans ?_ (sq_sum_le_card_mul_sum_sq (s := D) (f := fun d => ‖R d‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hunit i hi d)
  calc
    _ ≤ ∑ i ∈ I \ T, q i := by
      have hq : (c - η) * (∑ d ∈ D, ‖R d‖ ^ 2) ≤ ∑ i ∈ I, q i := by
        rw [sub_mul]
        exact sub_le_iff_le_add.mpr (by rw [add_comm]; linarith)
      rw [← sum_sdiff hT] at hq
      rw [sub_mul]
      exact sub_le_iff_le_add.mpr (hq.trans (add_le_add le_rfl miss))
    _ ≤ B ^ 2 * ∑ i ∈ I \ T, w i * ‖testSum Y b (χ i)‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi, ht⟩ := mem_sdiff.mp hi
      unfold q D R
      rw [testSum_table _ _ _ _ _ (hχ i hi), norm_mul, mul_pow, mul_left_comm (B ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i hi ht) 2)
          (sq_nonneg _)) (hw i hi)
    _ ≤ B ^ 2 * ∑ i ∈ I, w i * ‖testSum Y b (χ i)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        sdiff_subset (fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _))) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [add_mul]; linarith) (sq_nonneg _)

/-- Bound the difference table by testing the first input. It suffices
to check Gram row errors on the lag set alone. For `η < c`, division by
`c - η` gives an energy loss factor of `(c + η) / (c - η)`. -/
theorem lag_energy_le (X Y : Finset G) (a b : G → ℂ) {B : ℝ}
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hrow : ∀ d ∈ lags X Y, ∑ e ∈ lags X Y, ‖defect I w χ c (d - e)‖ ≤ η)
    (ha : ∀ i ∈ I, ‖testSum X a (fun x => conj (χ i x))‖ ≤ B) :
    (c - η) * ∑ d ∈ lags X Y, ‖table X Y a b d‖ ^ 2 ≤
      B ^ 2 * ((c + η) * ∑ y ∈ Y, ‖b y‖ ^ 2) := by
  simpa using lag_energy_le_off ∅ X Y a b hχ hw hc hη hrow (empty_subset I)
    (by simp) (fun i hi _ => ha i hi)

/-- Exact orthogonality on differences gives the bound without a loss.
The total sampling mass can be any positive real number. -/
theorem lag_energy_le_of_orthogonal (X Y : Finset G) (a b : G → ℂ) {B : ℝ}
    (hχ : ∀ i ∈ I, ∀ y x, χ i (y - x) = χ i y * conj (χ i x))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hc : 0 < c)
    (hortho : ∀ d ∈ lags X Y, ∀ e ∈ lags X Y,
      (∑ i ∈ I, (w i : ℂ) * χ i (d - e)) = if d = e then (c : ℂ) else 0)
    (ha : ∀ i ∈ I, ‖testSum X a (fun x => conj (χ i x))‖ ≤ B) :
    ∑ d ∈ lags X Y, ‖table X Y a b d‖ ^ 2 ≤ B ^ 2 * ∑ y ∈ Y, ‖b y‖ ^ 2 := by
  have hrow (d : G) (hd : d ∈ lags X Y) :
      ∑ e ∈ lags X Y, ‖defect I w χ c (d - e)‖ ≤ 0 := by
    refine le_of_eq (sum_eq_zero fun e he => ?_)
    simp [defect, hortho d hd e he, sub_eq_zero]
  have h := lag_energy_le X Y a b hχ hw hc.le le_rfl hrow ha
  rw [sub_zero, add_zero, mul_left_comm (B ^ 2)] at h
  exact le_of_mul_le_mul_left h hc

/-- Integer lags with missing frequencies. Distinct lag residues suffice.
The estimate is informative when the product of the two cardinalities
on the left is smaller than the sampling period. -/
theorem int_lag_energy_le_off (X Y : Finset ℤ) (a b : ℤ → ℂ)
    (m : ℕ) [NeZero m] (T : Finset (ZMod m)) {B : ℝ}
    (hsep : Set.InjOn (fun d : ℤ => (d : ZMod m)) (lags X Y))
    (ha : ∀ i : ZMod m, i ∉ T → ‖testSum X a
      (fun x => conj (ZMod.stdAddChar (i * (x : ZMod m))))‖ ≤ B) :
    ((m : ℝ) - T.card * (lags X Y).card) * ∑ d ∈ lags X Y, ‖table X Y a b d‖ ^ 2 ≤
      B ^ 2 * (m * ∑ y ∈ Y, ‖b y‖ ^ 2) := by
  let χ (i : ZMod m) (x : ℤ) := ZMod.stdAddChar (i * (x : ZMod m))
  have hχ : ∀ i ∈ univ, ∀ y x, χ i (y - x) = χ i y * conj (χ i x) := by
    intro i _ x y
    unfold χ
    rw [Int.cast_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have hrow (d : ℤ) (hd : d ∈ lags X Y) :
      ∑ e ∈ lags X Y, ‖defect univ (fun _ => 1) χ m (d - e)‖ ≤ 0 := by
    refine le_of_eq (sum_eq_zero fun e he => ?_)
    unfold defect χ
    have h0 : ((d - e : ℤ) : ZMod m) = 0 ↔ d = e := by
      rw [Int.cast_sub, sub_eq_zero]
      exact ⟨fun h => hsep hd he h, fun h => congrArg _ h⟩
    simp only [Complex.ofReal_one, one_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m),
      ZMod.card, h0, Complex.ofReal_natCast, Nat.cast_ite, Nat.cast_zero, sub_eq_zero, sub_self, norm_zero]
  have hc : 0 ≤ (m : ℝ) := by positivity
  simpa using lag_energy_le_off (w := fun _ => 1) T X Y a b hχ (fun _ _ => zero_le_one)
    hc le_rfl hrow (subset_univ _) (fun i _ d => (AddChar.norm_apply _ _).le)
    (fun i _ hi => ha i hi)

/-- Integer lags sampled on a complete cyclic grid. Distinct attainable lags
must have distinct residues, even if they lie far outside a single period. -/
theorem int_lag_energy_le (X Y : Finset ℤ) (a b : ℤ → ℂ)
    (m : ℕ) [NeZero m] {B : ℝ}
    (hsep : Set.InjOn (fun d : ℤ => (d : ZMod m)) (lags X Y))
    (ha : ∀ i : ZMod m, ‖testSum X a
      (fun x => conj (ZMod.stdAddChar (i * (x : ZMod m))))‖ ≤ B) :
    ∑ d ∈ lags X Y, ‖table X Y a b d‖ ^ 2 ≤ B ^ 2 * ∑ y ∈ Y, ‖b y‖ ^ 2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_of_mul_le_mul_left _ hm
  rw [mul_left_comm (m : ℝ) (B ^ 2)]
  simpa using int_lag_energy_le_off X Y a b m ∅ hsep (fun i _ => ha i)

end GoldbachCircleToolkit.WeightedLagEnergyKit
