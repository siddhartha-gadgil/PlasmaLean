/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelCertificate

/-! # Half-open energy panels for the relativistic Gaussian comparisons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ : ℝ} {i : ℕ}

/-- Integrability on each panel for any continuous observable of its constant sample. -/
theorem panel_int (θ : ℝ) (i : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => gammaWeight (x/θ)/θ*g x) (panel i) := by
  have c : Continuous (fun x => gammaWeight (x/θ)/θ*g x) := by
    unfold gammaWeight
    fun_prop
  exact c.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- The half-open convention causes no duplication of node values. The right
endpoint of the entire range is outside all panels, so there is no outer atom. -/
theorem panel_sum (ht : 0 < θ) (f : ℕ → ℝ) (m : ℝ → ℝ → ℝ)
    (c : ∀ y, Continuous (m y)) (z : ∀ x, m 0 x = 0) :
    average θ (fun x => m (step f x) x) =
      ∑ i ∈ grid, ∫ x in panel i, gammaWeight (x/θ)/θ*m (f i) x := by
  let F := fun x => gammaWeight (x/θ)/θ*m (step f x) x
  have eq (j : ℕ) (g : j ∈ grid) :
      EqOn F (fun x => gammaWeight (x/θ)/θ*m (f j) x) (panel j) := by
    intro x hx
    simp only [F,step_eq f g hx]
  have extF : ∫ x in Ioi 0, F x = ∫ x in node 256..node 2624, F x := by
    rw [intervalIntegral.integral_of_le (by norm_num [node]),
      ← integral_Ico_eq_integral_Ioc,show node 256 = 8 by norm_num [node],
      show node 2624 = 82 by norm_num [node]]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => lt_of_lt_of_le (by norm_num) hx.1) ?_
    intro x hx
    simp only [F,step_off f hx.2,z, mul_zero]
  have hint : ∀ j ∈ Ico 256 2624, IntervalIntegrable F volume (node j) (node (j+1)) := by
    intro j hj
    have g : j ∈ grid := Finset.mem_Ico.mpr hj
    have le : node j ≤ node (j+1) := (node_bounds g).2.2.2.2.1.le
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (f := F) le]
    exact (panel_int θ j (c (f j))).congr_fun (eq j g).symm measurableSet_Ico
  rw [physical_density ht,extF,← intervalIntegral.sum_integral_adjacent_intervals_Ico
    (by norm_num : 256 ≤ (2624:ℕ)) hint]
  refine Finset.sum_congr rfl fun j hj => ?_
  have le : node j ≤ node (j+1) := (node_bounds hj).2.2.2.2.1.le
  rw [intervalIntegral.integral_of_le le,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico (eq j hj)

/-- A constant panel contribution subdivides the ordinate by 32. -/
theorem constant (hi : i ∈ grid) (a : ℝ) : ∫ _x in panel i, a = a/32 := by
  rw [setIntegral_const,panel,Real.volume_real_Ico_of_le (node_bounds hi).2.2.2.2.1.le,
    smul_eq_mul]
  unfold right node
  push_cast
  ring

/-- A piecewise upper bound, without requiring continuity across panel edges. -/
theorem panel_le (ht : 0 < θ) (f : ℕ → ℝ) (m : ℝ → ℝ → ℝ)
    (c : ∀ y, Continuous (m y)) (z : ∀ x, m 0 x = 0) (s : ℕ → ℝ)
    (h : ∀ j ∈ grid, ∀ x ∈ panel j, gammaWeight (x/θ)/θ*m (f j) x ≤ s j) :
    average θ (fun x => m (step f x) x) ≤ (∑ j ∈ grid, s j)/32 := by
  rw [panel_sum ht f m c z,Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← constant hj]
  exact setIntegral_mono_on (panel_int θ j (c (f j)))
    (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico (h j hj)

/-- The corresponding lower sum. -/
theorem le_panel (ht : 0 < θ) (f : ℕ → ℝ) (m : ℝ → ℝ → ℝ)
    (c : ∀ y, Continuous (m y)) (z : ∀ x, m 0 x = 0) (s : ℕ → ℝ)
    (h : ∀ j ∈ grid, ∀ x ∈ panel j, s j ≤ gammaWeight (x/θ)/θ*m (f j) x) :
    (∑ j ∈ grid, s j)/32 ≤ average θ (fun x => m (step f x) x) := by
  rw [panel_sum ht f m c z,Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← constant hj]
  exact setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
    (panel_int θ j (c (f j))) measurableSet_Ico (h j hj)

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
