/-
Copyright (c) 2026 StudyingFather

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from StudyingFather's published RankedSampling.lean in
CGandGameEngineLearner/goldbach-proofs, commit 0d948f28d083a54a0811784e24c092d2f7062737.
This version uses a direct finite image argument for the orbit size.
-/
import Mathlib

/-!
# Convergence of ranked random permutation cycles

`RankBeta.ranked_limit` applies to a sequence of arbitrary probability laws
on permutations of finite types whose cardinalities tend to infinity.
It compares normalized cycle lengths in decreasing order with the decreasing
rearrangement of a stick-breaking process with independent Beta(1, r + 1)
fractions. The caller supplies this process and its measurable rearrangement.

* `RankBeta.MomentLower` asks for a uniform lower bound on expected counts
  of ordered roots on distinct cycles with prescribed lengths.
* `RankPerm.bound` controls the total probability of drawing such roots
  successively without replacement of entire cycles.
* `RankBeta.discrete_grid` compares a finite set of possible length tuples
  with disjoint boxes in the space of stick fractions.
* `RankBeta.ranked_limit` uses the lower bound twice, for a bounded Lipschitz
  test and its negative. The mass left over after the sample controls the tail.

The example file derives convergence of the mean length of any fixed rank.
-/

namespace GoldbachCircleToolkit.RankedCycles

noncomputable section
namespace RankBeta
open MeasureTheory Finset
def Box {m : ℕ} (a b z : Fin m → ℝ) := ∀ j, a j < z j ∧ z j ≤ b j
/-- A decreasing nonnegative sequence of total mass at most one. -/
def Good (p : ℕ → ℝ) := Antitone p ∧ (∀ i, 0 ≤ p i) ∧
  ∀ s : Finset ℕ, ∑ i ∈ s, p i ≤ 1
/-- Some distinct entries agree with the successive pieces cut from a unit stick. -/
def Seen {m : ℕ} (p : ℕ → ℝ) (z : Fin m → ℝ) :=
  ∃ e : Fin m ↪ ℕ, ∀ i, p (e i) = z i * ∏ j ∈ Iio i, (1-z j)
def mass {m : ℕ} (q : ℕ) (a b : Fin m → ℝ) : ℝ :=
  ∏ j, ((1-a j)^q - (1-b j)^q)

def cut (u : ℕ → ℝ) (i : ℕ) := u i * ∏ j ∈ range i, (1-u j)

theorem cut_sum (u : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, cut u i = 1 - ∏ j ∈ range m, (1-u j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, prod_range_succ, ih, cut]; ring

theorem permGood (p u : ℕ → ℝ) (e : Equiv.Perm ℕ)
    (hs : ∀ i, 0 < u i ∧ u i < 1) (h : Antitone p)
    (hr : ∀ i, p i = cut u (e i)) : Good p := by
  have hp (i : ℕ) : 0 ≤ cut u i := by
    exact mul_nonneg (hs i).1.le (prod_nonneg fun j _ => sub_nonneg.mpr (hs j).2.le)
  refine ⟨h,fun i => (hr i).symm ▸ hp _,fun s => ?_⟩
  let t := s.image e
  let n := t.sup id + 1
  have sub : t ⊆ range n := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hx))
  calc
    _ = ∑ i ∈ t, cut u i := by
      rw [sum_image e.injective.injOn]
      exact sum_congr rfl fun i _ => hr i
    _ ≤ ∑ i ∈ range n, cut u i := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hp i
    _ ≤ 1 := by
      rw [cut_sum]
      exact sub_le_self _ (prod_nonneg fun j _ => sub_nonneg.mpr (hs j).2.le)

theorem before_prod {m : ℕ} (u : ℕ → ℝ) (i : Fin m) :
    ∏ j ∈ Iio i, (1-u j.val) = ∏ j ∈ range i.val, (1-u j) := by
  have he : (Iio i).image Fin.val = range i.val := by
    ext t
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact Fin.lt_def.mp (mem_Iio.mp hj)
    · intro ht
      exact ⟨⟨t,ht.trans i.isLt⟩, mem_Iio.mpr (Fin.lt_def.mpr ht), rfl⟩
  rw [← he,prod_image Fin.val_injective.injOn]

theorem permSeen (p u : ℕ → ℝ) (e : Equiv.Perm ℕ)
    (hr : ∀ i, p i = cut u (e i)) (m : ℕ) :
    Seen p (fun i : Fin m => u i.val) := by
  refine ⟨⟨fun i => e.symm i.val, e.symm.injective.comp Fin.val_injective⟩,?_⟩
  intro i
  change p (e.symm i.val) = u i.val * ∏ j ∈ Iio i, (1-u j.val)
  rw [hr,e.apply_symm_apply,cut,before_prod]

theorem sorted_lower {m : ℕ} {w : Fin m → ℝ} {p : ℕ → ℝ} (hp : Good p)
    (hw : ∃ e : Fin m ↪ ℕ, ∀ i, w i ≤ p (e i)) (i : Fin m) :
    w (Tuple.sort (fun j => -w j) i) ≤ p i.val := by
  obtain ⟨e,he⟩ := hw
  let σ := Tuple.sort (fun j => -w j)
  by_contra! h
  have hc : (Iic i).card ≤ (range i.val).card := by
    refine card_le_card_of_injOn (fun j => e (σ j)) ?_ (e.injective.comp σ.injective).injOn
    intro j hj
    have hh : -w (σ j) ≤ -w (σ i) :=
      Tuple.monotone_sort (fun l => -w l) (mem_Iic.mp hj)
    have lt := lt_of_lt_of_le h ((neg_le_neg_iff.mp hh).trans (he (σ j)))
    exact mem_range.mpr (lt_of_not_ge fun g => (hp.1 g).not_gt lt)
  simp at hc

theorem match_error {m : ℕ} {w : Fin m → ℝ} {p r : ℕ → ℝ}
    (hp : Good p) (hr : Good r)
    (hw : ∃ e : Fin m ↪ ℕ, ∀ i, w i ≤ p (e i))
    (hv : ∃ e : Fin m ↪ ℕ, ∀ i, w i ≤ r (e i))
    (t : Finset ℕ) : ∑ i ∈ t, |p i - r i| ≤ 2 * (1 - ∑ i, w i) := by
  let u := t ∪ range m
  let σ := Tuple.sort (fun j => -w j)
  have hw' : ∑ i, w i ≤ ∑ i ∈ u, min (p i) (r i) := by
    calc
      _ = ∑ i, w (σ i) := (Equiv.sum_comp σ w).symm
      _ ≤ ∑ i : Fin m, min (p i.val) (r i.val) :=
        sum_le_sum fun i _ => le_min (sorted_lower hp hw i) (sorted_lower hr hv i)
      _ = ∑ i ∈ range m, min (p i) (r i) :=
        Fin.sum_univ_eq_sum_range (fun i => min (p i) (r i)) m
      _ ≤ ∑ i ∈ u, min (p i) (r i) := sum_le_sum_of_subset_of_nonneg
        subset_union_right (fun i _ _ => le_min (hp.2.1 i) (hr.2.1 i))
  calc
    _ ≤ ∑ i ∈ u, |p i-r i| :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => abs_nonneg _)
    _ = ∑ i ∈ u, (p i + r i - 2 * min (p i) (r i)) := by
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (p i) (r i) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
      linarith [hp.2.2 u,hr.2.2 u]

theorem match_lip (F : (ℕ → ℝ) → ℝ)
    (hl : ∀ x y, Summable (fun i => |x i-y i|) → |F x-F y| ≤ ∑' i, |x i-y i|)
    {m : ℕ} {w : Fin m → ℝ} {p r : ℕ → ℝ} (hp : Good p) (hr : Good r)
    (hw : ∃ e : Fin m ↪ ℕ, ∀ i, w i ≤ p (e i))
    (hv : ∃ e : Fin m ↪ ℕ, ∀ i, w i ≤ r (e i)) :
    F p - F r ≤ 2 * (1 - ∑ i, w i) := by
  have h := match_error hp hr hw hv
  have nn : 0 ≤ fun i => |p i - r i| := fun _ => abs_nonneg _
  exact (le_abs_self _).trans ((hl p r (summable_of_sum_le nn h)).trans
    (Real.tsum_le_of_sum_le nn h))

def common {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :=
  a i * ∏ j ∈ Iio i, (1-b j)

theorem common_seen {m : ℕ} {a b z : Fin m → ℝ} (s : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1)
    {p : ℕ → ℝ} (hb : Box a b z) (h : Seen p z) :
    ∃ e : Fin m ↪ ℕ, ∀ i, common a b i ≤ p (e i) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e, fun i => ?_⟩
  rw [he,common]
  have nn (j : Fin m) (_ : j ∈ Iio i) : 0 ≤ 1-b j := sub_nonneg.mpr (s j).2.2.le
  exact mul_le_mul (hb i).1.le
    (prod_le_prod₀ nn (fun j _ => sub_le_sub_left (hb j).2 1))
    (prod_nonneg nn) ((s i).1.le.trans (hb i).1.le)

theorem common_sum {m : ℕ} (b : Fin m → ℝ) :
    ∑ i, common b b i = 1 - ∏ j, (1-b j) := by
  let u : ℕ → ℝ := fun j => if hj : j < m then b ⟨j,hj⟩ else 0
  have eb (i : Fin m) : u i.val = b i := by simp [u]
  have h := cut_sum u m
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.prod_univ_eq_prod_range] at h
  simp only [cut, ← before_prod, eb] at h
  exact h

def loss {m : ℕ} (b : Fin m → ℝ) (d : ℝ) :=
  (∏ j, (1-b j)) + m*d

theorem common_loss {m : ℕ} {a b : Fin m → ℝ} {d : ℝ}
    (s : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) (hw : ∀ i, b i-a i = d) :
    1 - ∑ i, common a b i ≤ loss b d := by
  have h : (∑ i, common b b i) - (∑ i, common a b i) ≤ ∑ _ : Fin m, d := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [common,common,← sub_mul,hw]
    exact mul_le_of_le_one_right (hw i ▸ sub_nonneg.mpr (s i).2.1.le)
      (prod_le_one₀ (fun j _ => sub_nonneg.mpr (s j).2.2.le)
        fun j _ => sub_le_self _ ((s j).1.trans (s j).2.1).le)
  rw [common_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold loss
  linarith

theorem box_weight (F : (ℕ → ℝ) → ℝ) (hb : ∀ x, |F x| ≤ 1)
    (hl : ∀ x y, Summable (fun i => |x i-y i|) → |F x-F y| ≤ ∑' i, |x i-y i|)
    {m : ℕ} {a b : Fin m → ℝ} {d : ℝ}
    (s : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) (hw : ∀ i, b i-a i = d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z p, Box a b z → Good p → Seen p z →
      c ≤ 1 + F p ∧ 1 + F p ≤ c + 2 * loss b d := by
  let R : Set ℝ := {t | ∃ z p, Box a b z ∧ Good p ∧ Seen p z ∧ t = 1 + F p}
  let A : Set ℝ := insert 2 R
  have ha : A.Nonempty := ⟨2, Set.mem_insert _ _⟩
  have hn : ∀ r ∈ A, (0:ℝ) ≤ r := by
    rintro r (rfl | ⟨z,p,hz,hp,hv,rfl⟩)
    · norm_num
    · linarith [(abs_le.mp (hb p)).1]
  refine ⟨sInf A, le_csInf ha hn,?_⟩
  intro z p hz hp hv
  have h0 := common_seen s hz hv
  have he (u r) (hu : Box a b u) (hr : Good r) (hu' : Seen r u) :
      1 + F p - 2 * loss b d ≤ 1 + F r := by
    have h1 := match_lip F hl hp hr h0 (common_seen s hu hu')
    linarith [common_loss s hw]
  refine ⟨csInf_le ⟨0,hn⟩ (Set.mem_insert_of_mem _ ⟨z,p,hz,hp,hv,rfl⟩),?_⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf ha
  rintro r (rfl | ⟨u,t,hu,ht,hu',rfl⟩)
  · exact (he z p hz hp hv).trans (by linarith [(abs_le.mp (hb p)).2])
  · exact he u t hu ht hu'

section Rectangles
variable {Θ : Type} [MeasurableSpace Θ] {m : ℕ}

def rect (U : Θ → ℕ → ℝ) (a b : Fin m → ℝ) (s : Finset (Fin m)) :=
  {θ | ∀ j, U θ j.val ≤ b j ∧ (j ∈ s → a j < U θ j.val)}

theorem rect_meas {U : Θ → ℕ → ℝ} (hu : Measurable U)
    (a b : Fin m → ℝ) (s : Finset (Fin m)) : MeasurableSet (rect U a b s) := by
  unfold rect
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ s
  · simp only [hi, true_implies, Set.ofPred_and]
    exact (measurableSet_le hu.eval measurable_const).inter
      (measurableSet_lt measurable_const hu.eval)
  · simp only [hi, false_implies, and_true]
    exact measurableSet_le hu.eval measurable_const

omit [MeasurableSpace Θ] in
theorem rect_sdiff (U : Θ → ℕ → ℝ) (a b : Fin m → ℝ)
    (s : Finset (Fin m)) (x : Fin m) :
    rect U a b (insert x s) = rect U a b s \ rect U a (Function.update b x (a x)) s := by
  ext θ
  constructor
  · intro h
    refine ⟨fun j => ⟨(h j).1,fun hj => (h j).2 (mem_insert_of_mem hj)⟩,?_⟩
    intro t
    have ht := (t x).1
    rw [Function.update_self] at ht
    exact (not_lt.mpr ht) ((h x).2 (mem_insert_self _ _))
  · rintro ⟨h,t⟩ j
    refine ⟨(h j).1, fun hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hc
    · by_contra! hn
      apply t
      intro i
      refine ⟨?_,(h i).2⟩
      by_cases eq : i = j
      · subst i
        simpa using hn
      · rw [Function.update_of_ne eq]
        exact (h i).1
    · exact (h j).2 hc

def part (q : ℕ) (a b : Fin m → ℝ) (s : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ s then (1-a i)^q - (1-b i)^q else 1 - (1-b i)^q

theorem part_insert (q : ℕ) (a b : Fin m → ℝ) (s : Finset (Fin m))
    (x : Fin m) (hx : x ∉ s) :
    ∏ i, part q a b (insert x s) i =
      (∏ i, part q a b s i) - ∏ i, part q a (Function.update b x (a x)) s i := by
  let d := univ.erase x
  have h1 : ∏ i ∈ d, part q a b (insert x s) i = ∏ i ∈ d, part q a b s i := by
    refine prod_congr rfl fun i hi => ?_
    simp [part,(mem_erase.mp hi).1]
  have h2 : ∏ i ∈ d, part q a (Function.update b x (a x)) s i =
      ∏ i ∈ d, part q a b s i := by
    refine prod_congr rfl fun i hi => ?_
    rw [part,part,Function.update_of_ne (mem_erase.mp hi).1]
  rw [← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase _ (part q a b s) (mem_univ x),
    ← mul_prod_erase _ (part q a (Function.update b x (a x)) s) (mem_univ x), h1, h2]
  simp only [part,mem_insert_self,ite_true,hx,ite_false,Function.update_self]
  ring

theorem box_measure {q : ℕ} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U : Θ → ℕ → ℝ} (hu : Measurable U)
    (hc : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^q))
    {a b : Fin m → ℝ} (s : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) :
    MeasurableSet {θ | Box a b (fun j => U θ j.val)} ∧
    ν.real {θ | Box a b (fun j => U θ j.val)} = mass q a b := by
  have all (t : Finset (Fin m)) (v : Fin m → ℝ) (hv : ∀ j, a j ≤ v j ∧ v j ≤ 1) :
      ν.real (rect U a v t) = ∏ j, part q a v t j := by
    induction t using Finset.induction_on generalizing v with
    | empty =>
      have h := hc m v (fun i => ⟨(s i).1.le.trans (hv i).1,(hv i).2⟩)
      simpa [rect,part,measureReal_def] using h
    | @insert x t hx ih =>
      let w := Function.update v x (a x)
      have hw (i) : a i ≤ w i ∧ w i ≤ 1 := by
        by_cases he : i = x
        · subst i
          simpa [w] using (hv x).1.trans (hv x).2
        · simpa [w,he] using hv i
      have sub : rect U a w t ⊆ rect U a v t := by
        intro θ hh j
        refine ⟨(hh j).1.trans ?_,(hh j).2⟩
        by_cases he : j = x
        · subst j
          simpa [w] using (hv x).1
        · simp [w,he]
      rw [rect_sdiff,measureReal_sdiff sub (rect_meas hu a w t),ih v hv,ih w hw]
      exact (part_insert _ _ _ _ _ hx).symm
  have hbox : {θ | Box a b (fun j => U θ j.val)} = rect U a b univ := by
    ext θ
    simp [Box,rect,and_comm]
  rw [hbox]
  refine ⟨rect_meas hu _ _ _,?_⟩
  rw [all _ b (fun i => ⟨(s i).2.1.le,(s i).2.2.le⟩)]
  simp [part,mass]

end Rectangles

theorem cover_bound (q : ℕ) (Θ : Type) [MeasurableSpace Θ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (U P : Θ → ℕ → ℝ)
    (hu : Measurable U) (hp : Measurable P)
    (hs : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hc : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^q))
    (hr : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (F : (ℕ → ℝ) → ℝ) (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (hl : ∀ x y, Summable (fun i => |x i-y i|) → |F x-F y| ≤ ∑' i, |x i-y i|)
    {m : ℕ} {I : Type} [Fintype I] (a b : I → Fin m → ℝ) (d : ℝ)
    (s : ∀ i j, 0 < a i j ∧ a i j < b i j ∧ b i j < 1)
    (hw : ∀ i j, b i j - a i j = d)
    (hd : ∀ i i' z, Box (a i) (b i) z → Box (a i') (b i') z → i = i') :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i z p, Box (a i) (b i) z → Good p → Seen p z → c i ≤ 1 + F p) ∧
      1 + (∫ θ, F (P θ) ∂ν) ≤ (∑ i, c i * mass q (a i) (b i)) +
        2 * (1 - (∑ i, mass q (a i) (b i)) + ∑ i, loss (b i) d * mass q (a i) (b i)) := by
  classical
  choose c cn cv using fun i => box_weight F hb hl (s i) (hw i)
  refine ⟨c,cn,fun i z p hz gp v => (cv i z p hz gp v).1,?_⟩
  let B : I → Set Θ := fun i => {θ | Box (a i) (b i) (fun j => U θ j.val)}
  let k : I → ℝ := fun i => 2 - c i - 2 * loss (b i) d
  let g : I → Θ → ℝ := fun i => (B i).indicator (fun _ => k i)
  have hm (i) : MeasurableSet (B i) := (box_measure hu hc (s i)).1
  have im (i) : Integrable (g i) ν := (integrable_const _).indicator (hm i)
  have ip : Integrable (fun θ => F (P θ)) ν := by
    refine Integrable.of_bound (hf.comp hp).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro θ
    rw [Real.norm_eq_abs]
    exact hb _
  have ig : Integrable (fun θ => ∑ i, g i θ) ν :=
    integrable_finsetSum _ (fun i _ => im i)
  have bound (θ : Θ) : F (P θ) + (∑ i, g i θ) ≤ 1 := by
    by_cases ex : ∃ i, θ ∈ B i
    · obtain ⟨i,hi⟩ := ex
      obtain ⟨ap,e,ep⟩ := hr θ
      have pg := permGood (P θ) (U θ) e (hs θ) ap ep
      have hg := (cv i _ _ hi pg (permSeen (P θ) (U θ) e ep m)).2
      rw [sum_eq_single i]
      · change F (P θ) + (B i).indicator (fun _ => k i) θ ≤ 1
        rw [Set.indicator_of_mem hi]
        unfold k
        linarith
      · intro j _ ne
        have hn : θ ∉ B j := fun hj => ne (hd j i _ hj hi)
        exact Set.indicator_of_notMem hn _
      · simp
    · push Not at ex
      rw [sum_eq_zero fun i _ => Set.indicator_of_notMem (ex i) _,add_zero]
      exact (abs_le.mp (hb _)).2
  have hh := integral_mono (ip.add ig) (integrable_const 1) bound
  have int_g (i) : (∫ θ, g i θ ∂ν) = k i * mass q (a i) (b i) := by
    rw [show g i = (B i).indicator (fun _ => k i) from rfl,
      integral_indicator_const _ (hm i), smul_eq_mul, mul_comm]
    exact congrArg (k i * ·) (box_measure hu hc (s i)).2
  simp only [Pi.add_apply] at hh
  rw [integral_add ip ig, integral_finsetSum _ (fun i _ => im i)] at hh
  simp only [int_g,integral_const,probReal_univ,one_smul,k,sub_mul,mul_assoc,
    sum_sub_distrib,←mul_sum] at hh
  linarith

def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
def node (n i : ℕ) : ℝ := ((i : ℝ) + 1) / (n + 2 : ℝ)
def lo {n : ℕ} (i : Fin n) := node n i.val
def hi {n : ℕ} (i : Fin n) := node n (i.val+1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_small (n : ℕ) : mesh n ≤ 1 / 2 := by
  unfold mesh
  exact one_div_le_one_div_of_le (by norm_num) (by simp)

theorem endpoint {n : ℕ} (i : Fin n) : 0 < lo i ∧ lo i < hi i ∧ hi i < 1 := by
  unfold lo hi node
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  push_cast
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right hn).mpr (by linarith),
    (div_lt_one hn).mpr (by linarith)⟩

theorem separation {n : ℕ} {i j : Fin n} (h : i < j) : hi i ≤ lo j := by
  unfold lo hi node
  exact div_le_div_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) 1) (by positivity)

theorem width {n : ℕ} (i : Fin n) : hi i - lo i = mesh n := by
  unfold hi lo node mesh
  push_cast
  ring

theorem separate_boxes {n m : ℕ} (v w : Fin m → Fin n) (z : Fin m → ℝ)
    (hv : Box (lo ∘ v) (hi ∘ v) z) (hw : Box (lo ∘ w) (hi ∘ w) z) : v = w := by
  funext j
  rcases lt_trichotomy (v j) (w j) with h|h|h
  · exact ((hw j).1.not_ge ((hv j).2.trans (separation h))).elim
  · exact h
  · exact ((hv j).1.not_ge ((hw j).2.trans (separation h))).elim

def prob {n : ℕ} (q : ℕ) (i : Fin n) : ℝ := (1-lo i)^q - (1-hi i)^q

theorem prob_nonneg (q : ℕ) {n : ℕ} (i : Fin n) : 0 ≤ prob q i :=
  sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (endpoint i).2.2.le)
    (sub_le_sub_left (endpoint i).2.1.le 1) q)

theorem prob_sum (q n : ℕ) :
    ∑ i : Fin n, prob q i = (1 - mesh n)^q - (mesh n)^q := by
  let f (i : ℕ) := (1-node n i)^q
  have hn : 1 - node n n = mesh n := by
    unfold mesh node
    field_simp
    ring
  have h0 : node n 0 = mesh n := by simp [node,mesh]
  calc
    _ = ∑ i ∈ range n, (f i - f (i+1)) := Fin.sum_univ_eq_sum_range (fun i => f i-f (i+1)) n
    _ = f 0 - f n := sum_range_sub' f n
    _ = _ := by simp only [f,hn,h0]

def rho (q : ℕ) : ℝ := q / ((q : ℝ) + 1)
theorem rho_nonneg (q : ℕ) : 0 ≤ rho q := by unfold rho; positivity

theorem rho_lt (q : ℕ) : rho q < 1 := by
  unfold rho
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem energy (q : ℕ) {x y : ℝ} (h : 0 ≤ y) (hy : y ≤ x) :
    y * (x^q-y^q) ≤ (q : ℝ) * x^q * (x-y) := by
  have hx := h.trans hy
  induction q with
  | zero => simp
  | succ q ih =>
    have step := mul_le_mul_of_nonneg_left ih hx
    have a := pow_le_pow_left₀ h hy (q+1)
    have b := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hy)
    rw [pow_succ,pow_succ] at b
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [step,b]

theorem residual_bound (q : ℕ) {x y : ℝ} (h : 0 ≤ y) (hy : y ≤ x) :
    y * (x^q-y^q) ≤ rho q * (x^(q+1)-y^(q+1)) := by
  unfold rho
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ,pow_succ]
  linarith only [energy q h hy]

theorem prob_le_one (q n : ℕ) : (∑ i : Fin n, prob q i) ≤ 1 := by
  rw [prob_sum]
  have h := mesh_pos n
  have hn := mesh_small n
  exact (sub_le_self _ (pow_nonneg h.le _)).trans
    (pow_le_one₀ (by linarith) (sub_le_self _ h.le))

theorem residual_sum (q n : ℕ) :
    (∑ i : Fin n, (1-hi i) * prob q i) ≤ rho q := by
  calc
    _ ≤ ∑ i : Fin n, rho q * prob (q+1) i := by
      refine sum_le_sum fun i _ => ?_
      exact residual_bound q (sub_nonneg.mpr (endpoint i).2.2.le)
        (sub_le_sub_left (endpoint i).2.1.le 1)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_of_le_one_right (rho_nonneg _) (prob_le_one _ _)

theorem power_gap (n : ℕ) {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) :
    1 - x^n ≤ n * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right (pow_le_one₀ h hx (n := n)) (sub_nonneg.mpr hx)]

theorem prob_gap {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) :
    1 - (∑ i : Fin n, prob q i)^m ≤ m * ((q:ℝ)+1) * mesh n := by
  have h := mesh_pos n
  have h1 : mesh n ≤ 1 := (mesh_small n).trans (by norm_num)
  have g : 1 - ∑ i : Fin n, prob q i ≤ ((q:ℝ)+1) * mesh n := by
    rw [prob_sum]
    have p := pow_le_of_le_one h.le h1 (Nat.ne_of_gt hq)
    linarith only [power_gap q (sub_nonneg.mpr h1) (sub_le_self (1:ℝ) h.le),p]
  rw [mul_assoc]
  exact (power_gap m (sum_nonneg (fun i _ => prob_nonneg q i)) (prob_le_one q n)).trans
    (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))

def volume (q : ℕ) {m n : ℕ} (v : Fin m → Fin n) := mass q (lo ∘ v) (hi ∘ v)

theorem volume_sum (q m n : ℕ) : ∑ v : Fin m → Fin n, volume q v =
    (∑ j : Fin n, prob q j)^m := by
  change ∑ v : Fin m → Fin n, ∏ i, prob q (v i) = _
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin n) => prob q i)]
  simp

theorem loss_sum (q m n : ℕ) :
    ∑ v : Fin m → Fin n, loss (hi ∘ v) (mesh n) * volume q v ≤
      (rho q)^m + m * mesh n := by
  have eq :
      ∑ v : Fin m → Fin n, (∏ i, (1-hi (v i))) * volume q v =
        (∑ j : Fin n, (1-hi j)*prob q j)^m := by
    change ∑ v : Fin m → Fin n, (∏ i, (1-hi (v i))) * (∏ i, prob q (v i)) = _
    simp only [←prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin n) => (1-hi i) * prob q i)]
    simp
  have p0 : 0 ≤ ∑ i : Fin n, prob q i := sum_nonneg fun i _ => prob_nonneg q i
  have p1 : 0 ≤ ∑ i : Fin n, (1-hi i)*prob q i := sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (endpoint i).2.2.le) (prob_nonneg q i)
  simp only [loss,Function.comp_apply,add_mul,sum_add_distrib,←mul_sum,eq,volume_sum]
  exact add_le_add (pow_le_pow_left₀ p1 (residual_sum q n) m)
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le)
      (pow_le_one₀ p0 (prob_le_one q n)))

theorem fine_grid {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (he : 0 < ε) :
    ∃ m n : ℕ, 2 * (1 - (∑ v : Fin m → Fin n, volume q v) +
      ∑ v : Fin m → Fin n, loss (hi ∘ v) (mesh n) * volume q v) ≤ ε := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4 by positivity) (rho_lt q)
  let B := (m:ℝ) * (q+1:ℝ) + m
  obtain ⟨n,hn⟩ := exists_nat_gt (4*B/ε)
  have ht : 4*B < (n:ℝ)*ε := (div_lt_iff₀ he).mp hn
  have hc : B * mesh n ≤ ε / 4 := by
    rw [mesh,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨m,n,?_⟩
  have h1 : 1 - (∑ v : Fin m → Fin n, volume q v) ≤ m * ((q:ℝ)+1) * mesh n := by
    rw [volume_sum]
    exact prob_gap hq n m
  unfold B at hc
  linarith only [hm,hc,h1,loss_sum q m n]

theorem approximate (q : ℕ) (hq : 1 ≤ q)
  (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ) (hu : Measurable U) (hp : Measurable P)
  (hs : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
  (hc : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
    (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^q))
  (hr : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
    ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
  (F : (ℕ → ℝ) → ℝ) (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1)
  (hl : ∀ x y, Summable (fun i => |x i-y i|) → |F x-F y| ≤ ∑' i, |x i-y i|)
  (ε : ℝ) (he : 0 < ε) :
  ∃ (m n : ℕ) (a b : Fin n → Fin m → ℝ) (c : Fin n → ℝ),
    (∀ i j, 0 < a i j ∧ a i j < b i j ∧ b i j < 1) ∧
    (∀ i i' z, Box (a i) (b i) z → Box (a i') (b i') z → i = i') ∧
    (∀ i, 0 ≤ c i) ∧
    (∀ i z p, Box (a i) (b i) z → Good p → Seen p z → c i ≤ 1 + F p) ∧
    1 + (∫ θ, F (P θ) ∂ν) ≤ (∑ i, c i * mass q (a i) (b i)) + ε := by
  obtain ⟨m,n,hgrid⟩ := fine_grid hq he
  let I := Fin m → Fin n
  let A : I → Fin m → ℝ := fun v => lo ∘ v
  let B : I → Fin m → ℝ := fun v => hi ∘ v
  obtain ⟨c,h0,hc0,hc1⟩ :=
    cover_bound q Θ ν U P hu hp hs hc hr F hf hb hl A B (mesh n)
      (fun v j => endpoint (v j)) (fun v j => width (v j)) separate_boxes
  let e := (Fintype.equivFin I).symm
  refine ⟨m,Fintype.card I,A ∘ e,B ∘ e,c ∘ e,?_,?_,?_,?_,?_⟩
  · exact fun i j => endpoint (e i j)
  · exact fun i i' z hi hi' => e.injective (separate_boxes (e i) (e i') z hi hi')
  · exact fun i => h0 _
  · exact fun i => hc0 (e i)
  · rw [show (∑ i, (c ∘ e) i * mass q ((A ∘ e) i) ((B ∘ e) i)) =
        ∑ i, c i * mass q (A i) (B i) from
        Equiv.sum_comp e (fun i => c i * mass q (A i) (B i))]
    exact hc1.trans (add_le_add le_rfl hgrid)

end RankBeta
end

noncomputable section
namespace RankBeta
open Finset Filter

def rem {m : ℕ} (N : ℕ) (j : Fin m → ℕ) (i : Fin m) := N - ∑ s ∈ Iio i, j s
def rest {m : ℕ} (N : ℕ) (j : Fin m → ℕ) := N - ∑ s, j s
def ratios {m : ℕ} (N : ℕ) (j : Fin m → ℕ) (i : Fin m) : ℝ := j i / (rem N j i : ℝ)
def price {m : ℕ} (r N : ℕ) (j : Fin m → ℕ) : ℝ :=
  ((r:ℝ)+1)^m * ((rest N j : ℝ)/N)^r * ∏ i, (rem N j i : ℝ)⁻¹

/-- The mesh weight at j/N for one Beta(1, r + 1) fraction. -/
def kernel (r N j : ℕ) : ℝ :=
  ((r:ℝ)+1) * (((N-j:ℕ):ℝ) / N)^r * (N:ℝ)⁻¹

theorem pow_incr (q : ℕ) {x y : ℝ} (h : 0 ≤ y) (hy : y ≤ x) :
    x^(q+1) - y^(q+1) ≤ ((q:ℝ)+1) * x^q * (x-y) := by
  rw [pow_succ,pow_succ]
  linarith only [energy q h hy]

theorem kernel_bound (r N j : ℕ) (hj : j < N) :
    (1-(j:ℝ)/N)^(r+1) - (1-((j+1:ℕ):ℝ)/N)^(r+1) ≤ kernel r N j := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hx : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast hj
  have h : 0 ≤ 1-((j+1:ℕ):ℝ)/N := sub_nonneg.mpr ((div_le_one hn).mpr hx)
  have hy : 1-((j+1:ℕ):ℝ)/N ≤ 1-(j:ℝ)/N :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by push_cast; linarith) hn.le) _
  have a : (((N-j:ℕ):ℝ)/N) = 1-(j:ℝ)/N := by
    rw [Nat.cast_sub hj.le,sub_div,div_self hn.ne']
  have b : 1-(j:ℝ)/N - (1-((j+1:ℕ):ℝ)/N) = (N:ℝ)⁻¹ := by
    push_cast
    ring
  rw [kernel,a,← b]
  exact pow_incr r h hy

def index (N : ℕ) (x : ℝ) := ⌊x*N⌋₊ + 1

theorem index_le {N : ℕ} {x : ℝ} (h : 0 < x) (hx : x < 1) (hn : 0 < N) :
    index N x ≤ N := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  apply Nat.succ_le_of_lt
  exact (Nat.floor_lt (show 0 ≤ x*N by positivity)).mpr (mul_lt_of_lt_one_left hN hx)

theorem index_gt (N : ℕ) (x : ℝ) : x*N < index N x := by
  rw [index,Nat.cast_add_one]
  exact Nat.lt_floor_add_one _

theorem index_top {N : ℕ} {x : ℝ} (h : 0 < x) :
    (index N x : ℝ) ≤ x*N+1 := by
  rw [index,Nat.cast_add_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) 1

theorem bounds {N : ℕ} {a b : ℝ} (s : 0 < a ∧ a < b ∧ b < 1) (hn : 0 < N)
    {j : ℕ} (hj : j ∈ Ico (index N a) (index N b)) :
    j < N ∧ a*N ≤ (j:ℝ) ∧ (1-b)*N ≤ ((N-j:ℕ):ℝ) ∧
      a < (j:ℝ)/N ∧ (j:ℝ)/N ≤ b := by
  obtain ⟨l,u⟩ := mem_Ico.mp hj
  have jn := u.trans_le (index_le (s.1.trans s.2.1) s.2.2 hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have h1 := (index_gt N a).trans_le (Nat.cast_le.mpr l)
  have h2 : (j:ℝ) ≤ b*N := (Nat.cast_le.mpr (Nat.le_of_lt_succ u)).trans
    (Nat.floor_le (mul_nonneg (s.1.trans s.2.1).le hN.le))
  refine ⟨jn,h1.le,?_,(lt_div_iff₀ hN).mpr h1,(div_le_iff₀ hN).mpr h2⟩
  rw [Nat.cast_sub jn.le]
  linarith

theorem index_error (r : ℕ) {a : ℝ} (ha : 0 < a) (hal : a < 1) {N : ℕ} (hn : 0 < N) :
    (1-a)^(r+1) - (1-(index N a : ℝ)/N)^(r+1) ≤ ((r:ℝ)+1)/N := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have ha0 : 0 ≤ 1-(index N a : ℝ)/N := by
    exact sub_nonneg.mpr ((div_le_one hp).mpr (Nat.cast_le.mpr (index_le ha hal hn)))
  have hd : a < (index N a : ℝ)/N := (lt_div_iff₀ hp).mpr (index_gt N a)
  have h1 : (1-a) - (1-(index N a : ℝ)/N) ≤ 1/(N:ℝ) := by
    have h := div_le_div_of_nonneg_right (index_top (N := N) ha) hp.le
    rw [add_div,mul_div_cancel_right₀ _ hp.ne'] at h
    linarith
  apply (pow_incr r ha0 (sub_le_sub_left hd.le _)).trans
  calc
    _ ≤ (((r:ℝ)+1)*1) * (1/N) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr hal.le)
          (sub_le_self _ ha.le)) (by positivity)) h1 (by linarith) (by positivity)
    _ = _ := by ring

theorem kernel_sum {a b : ℝ} (s : 0 < a ∧ a < b ∧ b < 1)
    (r : ℕ) {N : ℕ} (hn : 0 < N) :
    ((1-a)^(r+1) - (1-b)^(r+1)) - ((r:ℝ)+1)/N ≤
      ∑ j ∈ Ico (index N a) (index N b), kernel r N j := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hab : index N a ≤ index N b := Nat.succ_le_succ
    (Nat.floor_mono (mul_le_mul_of_nonneg_right s.2.1.le hp.le))
  let f : ℕ → ℝ := fun k => (1-(k:ℝ)/N)^(r+1)
  have hb : f (index N b) ≤ (1-b)^(r+1) := by
    have b1 := index_le (s.1.trans s.2.1) s.2.2 hn
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hp).mpr (Nat.cast_le.mpr b1)))
      (sub_le_sub_left ((lt_div_iff₀ hp).mpr (index_gt N b)).le _) _
  have ha : (1-a)^(r+1) - f (index N a) ≤ ((r:ℝ)+1)/N :=
    index_error r s.1 (s.2.1.trans s.2.2) hn
  calc
    _ ≤ (-f (index N b)) - (-f (index N a)) := by linarith
    _ = ∑ j ∈ Ico (index N a) (index N b), (-f (j+1) - -f j) :=
      (sum_Ico_sub (fun j => -f j) hab).symm
    _ ≤ _ := sum_le_sum fun i hi => by
      rw [neg_sub_neg]
      exact kernel_bound r N i (bounds s hn hi).1

theorem scalar_eventual {a b : ℝ} (s : 0 < a ∧ a < b ∧ b < 1)
    (r : ℕ) {η : ℝ} (he : 0 < η) (T : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ (T:ℝ) ≤ (1-b)*N ∧
      ((1-a)^(r+1) - (1-b)^(r+1)) - η ≤
        ∑ j ∈ Ico (index N a) (index N b), kernel r N j := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((T:ℝ)/(1-b))
  obtain ⟨L,hL⟩ := exists_nat_ge (((r:ℝ)+1)/η)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop L,eventually_ge_atTop 1] with N nM nL hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have h1 := (div_le_iff₀ (sub_pos.mpr s.2.2)).mp (hM.trans (Nat.cast_le.mpr nM))
  have h2 := (div_le_iff₀ he).mp (hL.trans (Nat.cast_le.mpr nL))
  have hw : ((r:ℝ)+1)/N ≤ η := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨hn, by linarith, (sub_le_sub_left hw _).trans (kernel_sum s r hn)⟩

variable {m : ℕ}

def prepend (k : ℕ) (j : Fin m → ℕ) : Fin (m+1) → ℕ := Fin.cons k j

theorem prepend_inj {k l : ℕ} {j u : Fin m → ℕ}
    (h : prepend k j = prepend l u) : k = l ∧ j = u :=
  Fin.cons_inj.mp h

theorem prepend_sum (k : ℕ) (j : Fin m → ℕ) : (∑ i, prepend k j i) = k + ∑ i, j i := by
  simp [prepend,Fin.sum_univ_succ]

theorem rem_zero (N k : ℕ) (j : Fin m → ℕ) : rem N (prepend k j) 0 = N := by
  simp [rem,show Iio (0 : Fin (m+1)) = ∅ by ext; simp]

theorem rem_succ (N k : ℕ) (j : Fin m → ℕ) (i : Fin m) :
    rem N (prepend k j) i.succ = rem (N-k) j i := by
  have e : ∑ l ∈ Iio i.succ, prepend k j l = k + ∑ l ∈ Iio i, j l := by
    have hs {n : ℕ} (x : Fin n) : Iio x = univ.filter (fun y => y < x) := by
      ext y
      simp
    rw [hs,hs,sum_filter,sum_filter,Fin.sum_univ_succ]
    simp [prepend]
  rw [rem,rem,e,Nat.sub_add_eq]

theorem rest_cons (N k : ℕ) (j : Fin m → ℕ) :
    rest N (prepend k j) = rest (N-k) j := by
  rw [rest,rest,prepend_sum,Nat.sub_add_eq]

theorem price_cons (r N k : ℕ) (j : Fin m → ℕ) (h : k < N) :
    price r N (prepend k j) = kernel r N k * price r (N-k) j := by
  have h0 : (((N-k:ℕ):ℝ)) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt h).ne'
  have rat : (rest N (prepend k j) : ℝ) / N =
      (((N-k:ℕ):ℝ) / N) * (rest (N-k) j / (((N-k:ℕ):ℝ))) := by
    rw [rest_cons]
    field_simp
  unfold price kernel
  rw [rat,mul_pow,pow_succ,Fin.prod_univ_succ,rem_zero]
  simp only [rem_succ]
  ring

theorem price_nonneg (r N : ℕ) (j : Fin m → ℕ) :
    0 ≤ price r N j := by
  unfold price
  positivity

theorem prepend_box {a b : Fin (m+1) → ℝ} {k N : ℕ} {j : Fin m → ℕ}
    (h : a 0 < (k:ℝ)/N ∧ (k:ℝ)/N ≤ b 0)
    (hv : Box (a ∘ Fin.succ) (b ∘ Fin.succ) (ratios (N-k) j)) :
    Box a b (ratios N (prepend k j)) := by
  intro i
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa [ratios,rem_zero,show prepend k j 0 = k by simp [prepend]] using h
  · have e : prepend k j l.succ = j l := by simp [prepend]
    simpa only [ratios,rem_succ,e, Function.comp_apply] using hv l

def combine (S : Finset ℕ) (J : ℕ → Finset (Fin m → ℕ)) :
    Finset (Fin (m+1) → ℕ) :=
  S.biUnion fun k => (J k).image (prepend k)

theorem sum_combine (r N : ℕ) (S : Finset ℕ) (J : ℕ → Finset (Fin m → ℕ))
    (h : ∀ k ∈ S, k < N) :
    ∑ j ∈ combine S J, price r N j =
      ∑ k ∈ S, kernel r N k * ∑ j ∈ J k, price r (N-k) j := by
  have hd : Set.PairwiseDisjoint (↑S : Set ℕ) (fun k => (J k).image (prepend k)) := by
    intro k _ l _ ne
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨x,_,hx⟩ := mem_image.mp hj
    obtain ⟨y,_,hy⟩ := mem_image.mp hj'
    exact ne (prepend_inj (hx.trans hy.symm)).1
  rw [combine,sum_biUnion hd]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_image (fun _ _ _ _ he => (prepend_inj he).2),mul_sum]
  exact sum_congr rfl fun _ _ => price_cons _ _ _ _ (h k hk)

theorem slice_bound (q : ℕ) {a b : ℝ} (hs : 0 < a ∧ a < b ∧ b < 1) :
    0 ≤ (1-a)^q - (1-b)^q ∧ (1-a)^q - (1-b)^q ≤ 1 := by
  have h1 := sub_nonneg.mpr hs.2.2.le
  have h2 := sub_nonneg.mpr (hs.2.1.trans hs.2.2).le
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ h1 (sub_le_sub_left hs.2.1.le _) q),
    (sub_le_self _ (pow_nonneg h1 q)).trans (pow_le_one₀ h2 (sub_le_self _ hs.1.le))⟩

theorem mass_le_one (q : ℕ) {a b : Fin m → ℝ}
    (hs : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) : mass q a b ≤ 1 :=
  prod_le_one₀ (fun i _ => (slice_bound q (hs i)).1) (fun i _ => (slice_bound q (hs i)).2)

theorem product_loss {x y ε : ℝ} (he : 0 < ε) (hx : 0 ≤ x ∧ x ≤ 1) (hy : y ≤ 1) :
    x*y - ε ≤ (x-ε/3) * max 0 (y-ε/3) := by
  have hg : max 0 (y-ε/3) ≤ 1 := max_le zero_le_one (by linarith)
  have ha : y - max 0 (y-ε/3) ≤ ε/3 := by linarith only [le_max_right 0 (y-ε/3)]
  have hε : 0 ≤ ε/3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left ha hx.1,
    mul_le_of_le_one_left hε hx.2, mul_le_of_le_one_right hε hg, he]

theorem combined_valid {N : ℕ} {a b : Fin (m+1) → ℝ}
    {δ : ℝ} (hd : 0 < δ)
    (hs : 0 < a 0 ∧ a 0 < b 0 ∧ b 0 < 1) (hn : 0 < N)
    {J : ℕ → Finset (Fin m → ℕ)}
    (hv : ∀ k ∈ Ico (index N (a 0)) (index N (b 0)), ∀ j ∈ J k, (∑ i, j i) ≤ N-k ∧
      (∀ i, δ * ((N-k:ℕ):ℝ) ≤ j i) ∧ δ * ((N-k:ℕ):ℝ) ≤ rest (N-k) j ∧
      Box (a ∘ Fin.succ) (b ∘ Fin.succ) (ratios (N-k) j)) :
    ∀ j ∈ combine (Ico (index N (a 0)) (index N (b 0))) J,
      (∑ i, j i) ≤ N ∧ (∀ i, min (a 0) (δ*(1-b 0)) * N ≤ j i) ∧
      min (a 0) (δ*(1-b 0)) * N ≤ rest N j ∧ Box a b (ratios N j) := by
  intro z hz
  obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨hb,hc,hd',he⟩ := hv k hk j hj
  obtain ⟨h1,h2,h3,h4⟩ := bounds hs hn hk
  have fac : min (a 0) (δ*(1-b 0)) * N ≤ δ * ((N-k:ℕ):ℝ) := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hd.le
  refine ⟨?_,?_,?_,prepend_box h4 he⟩
  · rw [prepend_sum]
    omega
  · intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [prepend, Fin.cons_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)).trans h2
    · simpa [prepend] using fac.trans (hc l)
  · rw [rest_cons]
    exact fac.trans hd'

theorem combined_price {r N : ℕ} {a b : Fin (m+1) → ℝ}
    (hs : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) (hn : 0 < N)
    {ε : ℝ} (he : 0 < ε) {J : ℕ → Finset (Fin m → ℕ)}
    (hk : ((1-a 0)^(r+1) - (1-b 0)^(r+1)) - ε/3 ≤
      ∑ k ∈ Ico (index N (a 0)) (index N (b 0)), kernel r N k)
    (hv : ∀ k ∈ Ico (index N (a 0)) (index N (b 0)),
      mass (r+1) (a ∘ Fin.succ) (b ∘ Fin.succ) - ε/3 ≤ ∑ j ∈ J k, price r (N-k) j) :
    mass (r+1) a b - ε ≤
      ∑ j ∈ combine (Ico (index N (a 0)) (index N (b 0))) J, price r N j := by
  let x := (1-a 0)^(r+1) - (1-b 0)^(r+1)
  let y := mass (r+1) (a ∘ Fin.succ) (b ∘ Fin.succ)
  have eq : mass (r+1) a b = x*y := Fin.prod_univ_succ _
  have hy : y ≤ 1 := mass_le_one _ (fun i => hs i.succ)
  rw [sum_combine _ _ _ _ (fun _ hi => (bounds (hs 0) hn hi).1),eq]
  refine (product_loss he (slice_bound _ (hs 0)) hy).trans ?_
  apply (mul_le_mul_of_nonneg_right hk (le_max_left 0 (y-ε/3))).trans
  rw [sum_mul]
  refine sum_le_sum fun k hmem => mul_le_mul_of_nonneg_left ?_ (by unfold kernel; positivity)
  exact max_le (sum_nonneg fun j _ => price_nonneg _ _ j) (hv k hmem)

theorem discrete (r m : ℕ) (a b : Fin m → ℝ)
    (hs : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∃ J : Finset (Fin m → ℕ),
      (∀ j ∈ J, (∑ i, j i) ≤ N ∧ (∀ i, δ * N ≤ j i) ∧
        δ * N ≤ rest N j ∧ Box a b (ratios N j)) ∧
      mass (r+1) a b - ε ≤ ∑ j ∈ J, price r N j := by
  induction m generalizing ε with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    refine ⟨{Fin.elim0},?_,?_⟩
    · simp [rest,Box]
    · simpa [mass,price,rest,div_self hn'] using he.le
  | succ m ih =>
    have hε : 0 < ε/3 := by positivity
    obtain ⟨δ,hd,hv⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => hs i.succ) (ε/3) hε
    obtain ⟨T,hT⟩ := eventually_atTop.mp hv
    refine ⟨min (a 0) (δ*(1-b 0)),lt_min (hs 0).1 (mul_pos hd (sub_pos.mpr (hs 0).2.2)),?_⟩
    filter_upwards [scalar_eventual (hs 0) r hε T] with N hN
    obtain ⟨hn,hb,hk⟩ := hN
    let S := Ico (index N (a 0)) (index N (b 0))
    have valid : ∀ k ∈ S, T ≤ N-k := fun _ hi =>
      Nat.cast_le.mp (hb.trans (bounds (hs 0) hn hi).2.2.1)
    choose! J hgood hcost using fun k hi => hT (N-k) (valid k hi)
    exact ⟨combine S J,combined_valid hd (hs 0) hn hgood,combined_price hs hn he hk hcost⟩

end RankBeta
end

noncomputable section
namespace RankBeta
open Finset Filter

theorem common_delta {n : ℕ} {d : Fin n → ℝ} (h : ∀ i, 0 < d i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ d i := by
  have hn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (d i)⁻¹ :=
    fun i _ => (inv_pos.mpr (h i)).le
  have hp : 0 < (∑ i, (d i)⁻¹) + 1 :=
    zero_lt_one.trans_le (le_add_of_nonneg_left (sum_nonneg hn))
  refine ⟨_,inv_pos.mpr hp,fun i => (inv_le_comm₀ hp (h i)).mpr ?_⟩
  exact (single_le_sum hn (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)

theorem discrete_grid (r m n : ℕ)
    (a b : Fin n → Fin m → ℝ) (c : Fin n → ℝ) (F : (ℕ → ℝ) → ℝ)
    (hs : ∀ i j, 0 < a i j ∧ a i j < b i j ∧ b i j < 1)
    (hdis : ∀ i i' z, Box (a i) (b i) z → Box (a i') (b i') z → i = i')
    (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ i z p, Box (a i) (b i) z → Good p → Seen p z → c i ≤ 1 + F p)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (J : Finset (Fin m → ℕ)) (C : (Fin m → ℕ) → ℝ),
      (∀ j ∈ J, (∑ i, j i) ≤ N ∧ (∀ i, δ * N ≤ j i) ∧ δ * N ≤ rest N j ∧
        0 ≤ C j ∧ C j ≤ M ∧ ∀ p, Good p → Seen p (ratios N j) → C j ≤ 1 + F p) ∧
      (∑ i, c i * mass (r+1) (a i) (b i)) - ε ≤ ∑ j ∈ J, C j * price r N j := by
  let M := (∑ i, c i) + 1
  have hM : 0 < M :=
    zero_lt_one.trans_le (le_add_of_nonneg_left (sum_nonneg fun i _ => hc i))
  have leM : (∑ i, c i) ≤ M := le_add_of_nonneg_right zero_le_one
  have ht : 0 < ε/M := div_pos he hM
  choose d hd hv using fun i => discrete r m (a i) (b i) (hs i) _ ht
  obtain ⟨δ,hδ,hm⟩ := common_delta hd
  refine ⟨δ,M,hδ,hM,?_⟩
  filter_upwards [eventually_all.mpr hv] with N hN
  choose J hj hsum using hN
  have uniq {i i' : Fin n} {j : Fin m → ℕ} (hi : j ∈ J i) (hi' : j ∈ J i') :
      i = i' := hdis i i' _ (hj i _ hi).2.2.2 (hj i' _ hi').2.2.2
  have pd : Set.PairwiseDisjoint (↑(univ : Finset (Fin n)) : Set (Fin n)) J := by
    intro i _ i' _ hne
    exact disjoint_left.mpr fun _ hi hi' => hne (uniq hi hi')
  let C : (Fin m → ℕ) → ℝ := fun j => ∑ i, if j ∈ J i then c i else 0
  have eq (i : Fin n) {j : Fin m → ℕ} (hi : j ∈ J i) : C j = c i := by
    unfold C
    rw [sum_eq_single i,ite_eq_left hi]
    · exact fun k _ hne => ite_eq_right (fun hk => hne (uniq hk hi))
    · simp
  refine ⟨univ.biUnion J,C,?_,?_⟩
  · intro j hj'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj'
    obtain ⟨h1,h2,h3,h4⟩ := hj i j hi
    have le := mul_le_mul_of_nonneg_right (hm i) (Nat.cast_nonneg (α := ℝ) N)
    rw [eq i hi]
    exact ⟨h1,fun x => le.trans (h2 x),le.trans h3,hc i,
      (single_le_sum (s := univ) (fun k _ => hc k) (mem_univ i)).trans leM,
      fun p => hf i _ p h4⟩
  · have herr : (∑ i, c i) * (ε/M) ≤ ε :=
      (mul_le_mul_of_nonneg_right leM ht.le).trans_eq (mul_div_cancel₀ ε hM.ne')
    rw [sum_biUnion pd]
    apply (sub_le_sub_left herr _).trans
    rw [sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (hsum i) (hc i)).trans
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun j hj' => by rw [eq i hj'])
end RankBeta
end

noncomputable section
namespace RankPerm
open Equiv Equiv.Perm Finset Function RankBeta
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X)

variable {m : ℕ}

/-- Relative length of the cycle at rank i, starting at zero and padding with zeros. -/
def enum (σ : Perm X) (i : ℕ) : ℝ :=
 let above := fun k : ℕ => ∑ x : X, if k ≤ minimalPeriod σ x then (1:ℝ)/minimalPeriod σ x else 0
 ((((Finset.range (Fintype.card X+1)).filter (fun k => (i:ℝ) < above k)).sup id : ℕ):ℝ)/Fintype.card X

/-- Ordered roots with prescribed periods and no shared cycles. -/
def tuples (σ : Perm X) (j : Fin m → ℕ) : Finset (Fin m → X) :=
  univ.filter (fun x => (∀ i, minimalPeriod σ (x i) = j i) ∧
    ∀ i k, σ.SameCycle (x i) (x k) → i = k)

/-- The orbit includes the starting point, including for a fixed point. -/
def orbit (x : X) : Finset X := univ.filter (σ.SameCycle x)

theorem mem_orbit (x y : X) : y ∈ orbit σ x ↔ σ.SameCycle x y := by simp [orbit]

theorem orbit_card (x : X) : (orbit σ x).card = minimalPeriod σ x := by
  let visit (i : ℕ) := (σ : X → X)^[i] x
  have h : orbit σ x = (range (minimalPeriod σ x)).image visit := by
    ext y
    rw [mem_orbit,mem_image]
    constructor
    · intro hy
      obtain ⟨i,rfl⟩ := hy.exists_nat_pow_eq
      have hp := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
      refine ⟨i % minimalPeriod σ x,mem_range.mpr (Nat.mod_lt i hp),?_⟩
      rw [Perm.coe_pow]
      exact iterate_mod_minimalPeriod_eq
    · rintro ⟨i,_,rfl⟩
      unfold visit
      rw [← Perm.coe_pow]
      exact SameCycle.rfl.pow_right
  have hi : Set.InjOn visit ↑(range (minimalPeriod σ x)) :=
    fun _ ha _ hb => iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)
  rw [h,card_image_iff.mpr hi,card_range]

def circles : Finset (Finset X) := univ.image (orbit σ)

theorem in_circles (x : X) : orbit σ x ∈ circles σ := mem_image_of_mem _ (mem_univ _)

theorem orbit_eq (x y : X) : orbit σ x = orbit σ y ↔ σ.SameCycle x y := by
  constructor
  · intro e
    exact (mem_orbit _ _ _).mp (e.symm ▸ (mem_orbit _ _ _).mpr SameCycle.rfl)
  intro h
  ext z
  rw [mem_orbit,mem_orbit]
  exact ⟨h.symm.trans, h.trans⟩

theorem fibers (s : Finset X) (hs : s ∈ circles σ) :
    (univ.filter fun x => orbit σ x = s) = s := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hs
  ext x
  simp only [mem_filter,mem_univ,true_and,orbit_eq,mem_orbit]
  exact ⟨fun h => h.symm,fun h => h.symm⟩

theorem circle_pos (s : Finset X) (hs : s ∈ circles σ) : 0 < s.card := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hs
  exact card_pos.mpr ⟨y,(mem_orbit _ _ _).mpr SameCycle.rfl⟩

theorem circle_sum :
    ∑ s ∈ circles σ, s.card = Fintype.card X := by
  have h := sum_fiberwise_of_maps_to (s:=univ) (g:=orbit σ) (t:=circles σ)
    (fun x _ => in_circles σ x) (fun _ => (1:ℕ))
  rw [← show ∑ _ : X, (1:ℕ) = Fintype.card X by simp,←h]
  exact sum_congr rfl fun s hs => by simp [fibers σ s hs]

def level (k : ℕ) : ℝ := ∑ x, if k ≤ minimalPeriod σ x then (1:ℝ)/minimalPeriod σ x else 0

theorem level_eq (k : ℕ) : level σ k = ((circles σ).filter (fun s => k ≤ s.card)).card := by
  unfold level
  rw [← sum_fiberwise_of_maps_to (s:=univ) (g:=orbit σ) (t:=circles σ) (fun x _ => in_circles σ x)]
  rw [← nsmul_one,←sum_const, sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have h : ∀ x ∈ univ.filter fun x => orbit σ x = s, minimalPeriod σ x = s.card := by
    intro x hx
    rw [←orbit_card, (mem_filter.mp hx).2]
  rw [sum_congr rfl (fun x hx => show (if k ≤ minimalPeriod σ x then (1:ℝ)/minimalPeriod σ x else 0) =
    if k ≤ s.card then (1:ℝ)/s.card else 0 by rw [h x hx]),sum_const,fibers σ s hs,nsmul_eq_mul]
  have hpos : 0 < (s.card:ℝ) := by exact_mod_cast circle_pos σ s hs
  split_ifs <;> simp [hpos.ne']

def arrange : Fin (circles σ).card ≃ ↥(circles σ) :=
  (Tuple.sort fun i => OrderDual.toDual (((circles σ).equivFin.symm i).val.card)).trans
    (circles σ).equivFin.symm

theorem arrange_anti : Antitone (fun i => (arrange σ i).val.card) :=
  Tuple.monotone_sort fun i => OrderDual.toDual (((circles σ).equivFin.symm i).val.card)

theorem arrange_sum : ∑ i, (arrange σ i).val.card = Fintype.card X := by
  refine (Equiv.sum_comp (arrange σ) (fun s => s.val.card)).trans ?_
  exact (sum_attach _ _).trans (circle_sum σ)

theorem level_lt {i : Fin (circles σ).card} {k : ℕ} :
    (i.val:ℝ) < level σ k ↔ k ≤ (arrange σ i).val.card := by
  rw [level_eq,Nat.cast_lt]
  constructor
  · intro hi
    by_contra! hl
    have hc : ((circles σ).filter (fun s => k ≤ s.card)).card ≤ (Iio i).card := by
      have sub (s) (hs : s ∈ (circles σ).filter (fun s => k ≤ s.card)) := (mem_filter.mp hs).1
      refine card_le_card_of_injOn
        (fun s => if h : s ∈ circles σ then (arrange σ).symm ⟨s,h⟩ else i) ?_ ?_
      · intro s hs
        simp only [dite_eq_left (sub _ hs)]
        apply mem_Iio.mpr
        by_contra! he
        have h := arrange_anti σ he
        simp only [Equiv.apply_symm_apply] at h
        exact hl.not_ge ((mem_filter.mp hs).2.trans h)
      intro s hs t ht he
      simp only [dite_eq_left (sub _ hs),dite_eq_left (sub _ ht)] at he
      exact congrArg Subtype.val ((arrange σ).symm.injective he)
    rw [Fin.card_Iio] at hc
    exact hi.not_ge hc
  intro h
  have hc : (Iic i).card ≤ ((circles σ).filter (fun s => k ≤ s.card)).card := by
    refine card_le_card_of_injOn (fun j => (arrange σ j).val) ?_
      (Subtype.val_injective.comp (arrange σ).injective).injOn
    intro j hj
    exact mem_filter.mpr ⟨Subtype.property _, h.trans (arrange_anti σ (mem_Iic.mp hj))⟩
  rwa [Fin.card_Iic] at hc

end RankPerm
end

noncomputable section
namespace RankPerm
open RankBeta Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X) {m : ℕ}

def levels (i : ℕ) := (range (Fintype.card X+1)).filter fun k => (i:ℝ) < level σ k

theorem enum_eq (i : Fin (circles σ).card) :
    enum σ i.val = ((arrange σ i).val.card:ℝ) / Fintype.card X := by
  change (((levels σ i.val).sup id:ℕ):ℝ) / Fintype.card X = _
  have h : (levels σ i.val).sup id = (arrange σ i).val.card := by
    apply le_antisymm
    · exact Finset.sup_le fun k hk => (level_lt σ).mp (mem_filter.mp hk).2
    refine le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),?_⟩)
    exact (level_lt σ).mpr le_rfl
  rw [h]

theorem enum_zero {i : ℕ} (hi : (circles σ).card ≤ i) : enum σ i = 0 := by
  have h : levels σ i = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro k _
    rw [level_eq,Nat.cast_lt]
    exact not_lt.mpr ((card_filter_le _ _).trans hi)
  change (((levels σ i).sup id:ℕ):ℝ) / Fintype.card X = _
  simp [h]

theorem good (σ : Perm X) : Good (enum σ) := by
  have hn (i) : 0 ≤ enum σ i := by unfold enum; positivity
  refine ⟨?_,hn,?_⟩
  · intro i j hij
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine Finset.sup_le fun k hk => le_sup (f:=id) ?_
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,
      (show (i:ℝ) ≤ j by exact_mod_cast hij).trans_lt (mem_filter.mp hk).2⟩
  intro s
  let n := (circles σ).card
  have h : ∑ i ∈ range n, enum σ i ≤ 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [n,enum_eq,←sum_div,←Nat.cast_sum,arrange_sum]
    exact div_self_le_one _
  refine le_trans ?_ h
  rw [←sum_subset (inter_subset_left (s₂:=range n) (s₁:=s)) ?_]
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hn _)
  intro i hi hi'
  apply enum_zero
  exact le_of_not_gt (fun hh => hi' (mem_inter.mpr ⟨hi,mem_range.mpr hh⟩))

end RankPerm
end

noncomputable section
namespace RankPerm
open RankBeta Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X) {m : ℕ}

theorem rem_pos {N : ℕ} (j : Fin m → ℕ) (hj : ∑ i, j i < N) (i : Fin m) :
    0 < RankBeta.rem N j i := by
  exact Nat.sub_pos_of_lt (lt_of_le_of_lt (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hj)

theorem prod_rem {N : ℕ} (j : Fin m → ℕ) (hj : ∑ i, j i < N) (i : Fin m) :
    (∏ k ∈ Iio i, (1-ratios N j k)) = (RankBeta.rem N j i : ℝ) / N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero =>
      have h : Iio (0:Fin (m+1)) = ∅ := by ext k; simp
      simp [RankBeta.rem,h,hn.ne']
    | succ i ih =>
      have h : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
        rw [insert_Iio]
        ext k
        simp only [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc,Nat.lt_succ_iff]
      have hl : j i.castSucc + ∑ k ∈ Iio i.castSucc, j k < N := by
        rw [← sum_insert (by simp : i.castSucc ∉ Iio i.castSucc),←h]
        exact lt_of_le_of_lt (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hj
      have hle : j i.castSucc ≤ RankBeta.rem N j i.castSucc := by unfold RankBeta.rem;omega
      have e : RankBeta.rem N j i.succ = RankBeta.rem N j i.castSucc - j i.castSucc := by
        unfold RankBeta.rem
        rw [h,sum_insert (by simp)]
        omega
      have hp : 0 < (RankBeta.rem N j i.castSucc : ℝ) := by exact_mod_cast rem_pos j hj _
      rw [h,prod_insert (by simp),ih,e,Nat.cast_sub hle,ratios]
      field_simp

theorem seen (σ : Perm X) (j : Fin m → ℕ) (hj : ∑ i, j i < Fintype.card X)
    (hh : (tuples σ j).Nonempty) : Seen (enum σ) (ratios (Fintype.card X) j) := by
  obtain ⟨x,hx⟩ := hh
  obtain ⟨he,hd⟩ := (mem_filter.mp hx).2
  let f : Fin m → Fin (circles σ).card := fun i => (arrange σ).symm ⟨orbit σ (x i), in_circles σ _⟩
  have hf : Injective f := by
    intro i k hi
    exact hd i k ((orbit_eq _ _ _).mp (congrArg Subtype.val ((arrange σ).symm.injective hi)))
  refine ⟨⟨fun i => (f i).val, Fin.val_injective.comp hf⟩,?_⟩
  intro i
  change enum σ (f i).val = _
  rw [enum_eq,prod_rem j hj,ratios]
  have e : (arrange σ (f i)).val.card = j i := by simp [f,orbit_card,he]
  have hp : 0 < (RankBeta.rem (Fintype.card X) j i:ℝ) := by exact_mod_cast rem_pos j hj _
  rw [e,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

end RankPerm
end

noncomputable section
namespace RankPerm
open RankBeta Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Perm X) {m : ℕ}

def lengths (x : Fin m → X) (i : Fin m) := minimalPeriod σ (x i)

def uniqueCycles (x : Fin m → X) := ∀ i k, σ.SameCycle (x i) (x k) → i = k

def remaining (x : Fin m → X) : Finset X :=
  univ \ (univ.biUnion fun i => orbit σ (x i))

theorem remaining_card {x : Fin m → X} (hx : uniqueCycles σ x) :
    (remaining σ x).card = rest (Fintype.card X) (lengths σ x) := by
  have hd : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun i => orbit σ (x i) := by
    intro i _ k _ h
    refine disjoint_left.mpr fun y hi hk => h (hx _ _ ?_)
    exact ((mem_orbit _ _ _).mp hi).trans ((mem_orbit _ _ _).mp hk).symm
  rw [remaining,card_sdiff_of_subset (subset_univ _),card_univ,card_biUnion hd]
  simp only [orbit_card,rest,lengths]

def cost (N : ℕ) (j : Fin m → ℕ) : ℝ := ∏ i, (RankBeta.rem N j i : ℝ)⁻¹

theorem cost_nn (N : ℕ) (j : Fin m → ℕ) : 0 ≤ cost N j :=
  prod_nonneg fun _ _ => by positivity

def extend (x : Fin m → X) (y : X) : Fin (m+1) → X := Fin.snoc (α:=fun _ => X) x y

theorem extend_sub {x : Fin m → X} {y : X} (h : uniqueCycles σ (extend x y)) :
    uniqueCycles σ x ∧ y ∈ remaining σ x := by
  constructor
  · intro i k e
    apply Fin.castSucc_injective m
    exact h _ _ (by simpa [extend] using e)
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact Fin.castSucc_ne_last i (h _ _ (by simpa [extend] using (mem_orbit _ _ _).mp hi))

omit [Fintype X] [DecidableEq X] in
theorem cost_extend (N : ℕ) (x : Fin m → X) (y : X) :
    cost N (lengths σ (extend x y)) = cost N (lengths σ x) * (rest N (lengths σ x) : ℝ)⁻¹ := by
  have hs : Iio (Fin.last m) = univ.map Fin.castSuccEmb := by
    ext i
    cases i using Fin.lastCases
    · simp [Fin.castSucc_ne_last]
    case cast i =>
      exact iff_of_true (mem_Iio.mpr (Fin.castSucc_lt_last i)) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [cost,Fin.prod_univ_castSucc,cost]
  simp only [RankBeta.rem,Fin.Iio_castSucc,hs,sum_map,Fin.castSuccEmb_apply,lengths,extend,
    Fin.snoc_castSucc,rest]

def draw (x : Fin m → X) : ℝ :=
  if uniqueCycles σ x then cost (Fintype.card X) (lengths σ x) else 0

theorem draw_extend (x : Fin m → X) : ∑ y, draw σ (extend x y) ≤ draw σ x := by
  by_cases hx : uniqueCycles σ x
  · have sub : (univ.filter fun y => uniqueCycles σ (extend x y)) ⊆ remaining σ x :=
      fun y hy => (extend_sub _ (mem_filter.mp hy).2).2
    simp only [draw,hx,ite_true,cost_extend]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
      (mul_nonneg (cost_nn _ _) (by positivity))) ?_
    rw [remaining_card σ hx,mul_left_comm]
    exact mul_le_of_le_one_right (cost_nn _ _) mul_inv_le_one
  have hh (y) : ¬ uniqueCycles σ (extend x y) := fun h => hx (extend_sub _ h).1
  simp [draw,hh,hx]

theorem draw_le (m : ℕ) : ∑ x : Fin m → X, draw σ x ≤ 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp [draw,cost,uniqueCycles]
  | succ m ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => X)).sum_comp, Fintype.sum_prod_type, sum_comm]
    exact (sum_le_sum fun x _ => draw_extend σ x).trans ih

end RankPerm
end

noncomputable section
namespace RankPerm
open RankBeta Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

/-- Drawing a point uniformly among remaining points and removing its entire cycle
assigns total probability at most one to any finite family of length tuples. -/
theorem bound (σ : Perm X) (J : Finset (Fin m → ℕ)) :
    ∑ j ∈ J, ((tuples σ j).card:ℝ) * ∏ i, (RankBeta.rem (Fintype.card X) j i : ℝ)⁻¹ ≤ 1 := by
  have one (j : Fin m → ℕ) :
      ((tuples σ j).card:ℝ) * cost (Fintype.card X) j =
      ∑ x : Fin m → X, if lengths σ x = j then draw σ x else 0 := by
    rw [←nsmul_eq_mul,←sum_const,tuples,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have h : (∀ i, minimalPeriod σ (x i) = j i) ↔ lengths σ x = j := funext_iff.symm
    by_cases he : lengths σ x = j
    · subst j; simp [h,draw,uniqueCycles]; congr 1
    simp [h,he]
  change ∑ j ∈ J, ((tuples σ j).card:ℝ) * cost (Fintype.card X) j ≤ 1
  simp only [one]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (draw_le σ m)
  intro x _
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  unfold draw
  split_ifs
  · exact cost_nn _ _
  exact le_rfl

end RankPerm
end

noncomputable section
namespace RankBeta
open Finset Filter MeasureTheory Topology Equiv

/-- For each fixed sample size and positive interior margin δ, require the lower
estimate uniformly in the prescribed lengths. The margin applies to each
length and to the unsampled remainder, all relative to the original size.
Only the expected root count appears here, before dividing by the successive
numbers of available points. -/
def MomentLower (r : ℕ) (X : ℕ → Type) [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    (p : ∀ l, Perm (X l) → ℝ) : Prop :=
  ∀ (m : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → ∀ᶠ l : ℕ in atTop, ∀ j : Fin m → ℕ,
    (∑ i, j i) ≤ Fintype.card (X l) →
    (∀ i, δ * Fintype.card (X l) ≤ j i) →
    δ * Fintype.card (X l) ≤ rest (Fintype.card (X l)) j →
    (1-ε) * ((r:ℝ)+1)^m * ((rest (Fintype.card (X l)) j:ℝ) / Fintype.card (X l))^r ≤
      ∑ σ, p l σ * ((RankPerm.tuples σ j).card:ℝ)

section
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
open RankPerm

theorem value_sum_le (σ : Perm X) {J : Finset (Fin m → ℕ)} {C : (Fin m → ℕ) → ℝ}
    {F : (ℕ → ℝ) → ℝ} (hb : ∀ x, |F x| ≤ 1)
    (hj : ∀ j ∈ J, (∑ i, j i) < Fintype.card X ∧
      ∀ v, Good v → Seen v (ratios (Fintype.card X) j) → C j ≤ 1 + F v) :
    ∑ j ∈ J, C j * (((tuples σ j).card:ℝ) * cost (Fintype.card X) j) ≤
      1 + F (RankPerm.enum σ) := by
  have hp : 0 ≤ 1 + F (RankPerm.enum σ) := by
    linarith only [(abs_le.mp (hb (RankPerm.enum σ))).1]
  apply le_trans _ (mul_le_of_le_one_right hp (RankPerm.bound σ J))
  rw [mul_sum]
  refine sum_le_sum fun j hmem => ?_
  by_cases ht : (tuples σ j).Nonempty
  · have h := (hj j hmem).2 _ (good σ) (seen σ j (hj j hmem).1 ht)
    exact mul_le_mul_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg _) (cost_nn _ _))
  · simp [not_nonempty_iff_eq_empty.mp ht]

theorem finite_lower (r : ℕ) {p : Perm X → ℝ}
    (h0 : ∀ σ, 0 ≤ p σ) (h1 : ∑ σ, p σ = 1)
    {J : Finset (Fin m → ℕ)} {C : (Fin m → ℕ) → ℝ}
    {F : (ℕ → ℝ) → ℝ} (hb : ∀ x, |F x| ≤ 1)
    (hj : ∀ j ∈ J, (∑ i, j i) < Fintype.card X ∧
      ∀ v, Good v → Seen v (ratios (Fintype.card X) j) → C j ≤ 1 + F v)
    (hc : ∀ j ∈ J, 0 ≤ C j)
    {ε : ℝ}
    (hm : ∀ j ∈ J,
      (1-ε) * ((r:ℝ)+1)^m * ((rest (Fintype.card X) j:ℝ) / Fintype.card X)^r ≤
        ∑ σ, p σ * ((tuples σ j).card:ℝ)) :
    (1-ε) * (∑ j ∈ J, C j * price r (Fintype.card X) j) ≤
      1 + ∑ σ, p σ * F (RankPerm.enum σ) := by
  let v (σ : Perm X) (j : Fin m → ℕ) :=
    C j * (((tuples σ j).card:ℝ) * cost (Fintype.card X) j)
  calc
    _ ≤ ∑ j ∈ J, ∑ σ, p σ * v σ j := by
      rw [mul_sum]
      refine sum_le_sum fun j hmem => ?_
      apply le_trans (b := (∑ σ, p σ * ((tuples σ j).card:ℝ)) * (C j * cost (Fintype.card X) j))
      · apply le_trans _ (mul_le_mul_of_nonneg_right (hm j hmem)
          (mul_nonneg (hc j hmem) (cost_nn _ _)))
        unfold price cost
        exact le_of_eq (by ring)
      · rw [sum_mul]
        refine le_of_eq (sum_congr rfl fun σ _ => ?_)
        dsimp only [v]
        ring
    _ = ∑ σ, p σ * ∑ j ∈ J, v σ j := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => (mul_sum _ _ _).symm
    _ ≤ ∑ σ, p σ * (1 + F (RankPerm.enum σ)) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (value_sum_le σ hb hj) (h0 σ)
    _ = _ := by simp only [mul_add,mul_one,sum_add_distrib,h1]
end

theorem small_loss (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ 0 ≤ 1-η ∧ x-ε ≤ (1-η)*x := by
  let η := min 1 (ε / (|x| + 1))
  have ht : 0 < η := lt_min zero_lt_one (by positivity)
  have hs : η * (|x| + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hx := mul_le_mul_of_nonneg_left (le_abs_self x) ht.le
  exact ⟨η,ht,sub_nonneg.mpr (min_le_left _ _),by linarith⟩

theorem weighted_grid {r : ℕ} {X : ℕ → Type} [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {p : ∀ l, Perm (X l) → ℝ}
    (hX : Tendsto (fun l => Fintype.card (X l)) atTop atTop)
    (h0 : ∀ l σ, 0 ≤ p l σ) (h1 : ∀ l, ∑ σ, p l σ = 1)
    (hm : MomentLower r X p)
    {F : (ℕ → ℝ) → ℝ} (hb : ∀ x, |F x| ≤ 1)
    {m n : ℕ} {a b : Fin n → Fin m → ℝ} {c : Fin n → ℝ}
    (hs : ∀ i j, 0 < a i j ∧ a i j < b i j ∧ b i j < 1)
    (hdis : ∀ i i' z, Box (a i) (b i) z → Box (a i') (b i') z → i = i')
    (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ i z v, Box (a i) (b i) z → Good v → Seen v z → c i ≤ 1 + F v)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (∑ i, c i * mass (r+1) (a i) (b i)) - ε ≤
      1 + ∑ σ, p l σ * F (RankPerm.enum σ) := by
  have he' : 0 < ε/2 := by positivity
  let A := ∑ i, c i * mass (r+1) (a i) (b i)
  obtain ⟨η,hη,hη',hl⟩ := small_loss (A-ε/2) he'
  obtain ⟨δ,M,hδ,_,hg⟩ := discrete_grid r m n a b c F hs hdis hc hf _ he'
  filter_upwards [hm m η δ hη hδ,hX.eventually hg,hX.eventually (eventually_gt_atTop 0)]
    with l hm' hg' hn
  obtain ⟨J,C,hj,hprice⟩ := hg'
  have hp : (0:ℝ) < Fintype.card (X l) := by exact_mod_cast hn
  have ht (j) (h : j ∈ J) : (∑ i, j i) < Fintype.card (X l) := by
    have hrest : (0:ℝ) < rest (Fintype.card (X l)) j :=
      (mul_pos hδ hp).trans_le (hj j h).2.2.1
    have hpos := Nat.cast_pos.mp hrest
    unfold rest at hpos
    omega
  change A - ε ≤ _
  have e : A - ε = (A-ε/2) - ε/2 := by ring
  rw [e]
  apply (hl.trans (mul_le_mul_of_nonneg_left hprice hη')).trans
  exact finite_lower r (h0 l) (h1 l) hb
    (fun j h => ⟨ht j h,(hj j h).2.2.2.2.2⟩)
    (fun j h => (hj j h).2.2.2.1)
    (fun j h => hm' j (hj j h).1 (hj j h).2.1 (hj j h).2.2.1)

/-- Convergence of expected bounded measurable ℓ¹-Lipschitz tests on ranked
cycle lengths. The joint distribution function in hc specifies independent
Beta(1, r + 1) fractions. The permutation in hr rearranges the pieces. -/
theorem ranked_limit (r : ℕ) (X : ℕ → Type) [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    (p : ∀ l, Perm (X l) → ℝ)
    (hX : Tendsto (fun l => Fintype.card (X l)) atTop atTop)
    (h0 : ∀ l σ, 0 ≤ p l σ) (h1 : ∀ l, ∑ σ, p l σ = 1)
    (hm : MomentLower r X p)
    (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hu : Measurable U) (hp : Measurable P)
    (hs : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hc : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^(r+1)))
    (hr : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (F : (ℕ → ℝ) → ℝ) (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (hl : ∀ x y, Summable (fun i => |x i-y i|) → |F x-F y| ≤ ∑' i, |x i-y i|) :
    Tendsto (fun l => ∑ σ, p l σ * F (RankPerm.enum σ)) atTop (𝓝 (∫ θ, F (P θ) ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have d : 0 < δ/3 := by positivity
  have low (g : (ℕ → ℝ) → ℝ) (gm : Measurable g) (gb : ∀ x, |g x| ≤ 1)
      (gl : ∀ x y, Summable (fun i => |x i-y i|) → |g x-g y| ≤ ∑' i, |x i-y i|) :
      ∀ᶠ l in atTop, (∫ θ, g (P θ) ∂ν) - (∑ σ, p l σ * g (RankPerm.enum σ)) < δ := by
    obtain ⟨m,n,a,b,c,s,t,hc',hf',hg⟩ :=
      approximate (r+1) (Nat.succ_pos r) Θ ν U P hu hp hs hc hr g gm gb gl _ d
    filter_upwards [weighted_grid hX h0 h1 hm gb s t hc' hf' d] with l hl'
    linarith only [hg,hl',hd]
  have bm (x) : |-F x| ≤ 1 := by simpa using hb x
  have lm (x y) (h : Summable (fun i => |x i-y i|)) :
      |-F x - -F y| ≤ ∑' i, |x i-y i| := by
    rw [neg_sub_neg,abs_sub_comm]
    exact hl _ _ h
  filter_upwards [low F hf hb hl,low _ hf.neg bm lm] with l h2 h3
  simp only [Pi.neg_apply,integral_neg,mul_neg,sum_neg_distrib] at h3
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h2,h3]

end RankBeta
end

end GoldbachCircleToolkit.RankedCycles
