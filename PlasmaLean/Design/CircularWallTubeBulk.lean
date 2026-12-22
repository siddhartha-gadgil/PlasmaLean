/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSampleShellEndpoints

/-! # Upper bound on energy in a thin tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem CurvedFace.tube_bulk (i : CurvedFace) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < d →
      ∀ D ⊆ i.tube '' cutBox h, ∀ P : Space → ℝ, Continuous P → (∀ x, 0 ≤ P x) →
        (∫ x in D, P x) ≤ C * ∫ p in cutBox h, P (i.tube p) := by
  obtain ⟨d,pd,chart⟩ := i.normal_chart isOpen_univ (subset_univ _)
  obtain ⟨M,bd⟩ := (compact_cutBox d).exists_bound_of_continuousOn i.jac_continuous.continuousOn
  let C := |M| + 1
  refine ⟨d,C,pd,by unfold C; positivity,?_⟩
  intro h ph hd D sub P c nonneg
  have an := i.tube_analytic i.normal_analytic
  have cp := compact_cutBox h
  have int := c.continuousOn.integrableOn_compact (μ := volume) (cp.image an.continuous)
  refine (setIntegral_mono_set int (Eventually.of_forall nonneg) (Eventually.of_forall sub)).trans ?_
  have ms : MeasurableSet (openCell h) := measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [setIntegral_congr_set (seam_null (P := i.tube) (h := h) (fun x _ => (an x trivial).contDiffAt)),
    cell_change cart_preserves ms (fun x _ => (an x trivial).differentiableAt) (chart h ph hd).1,
    ← setIntegral_congr_set (cutBox_ae_openCell h),← integral_const_mul]
  have ct := c.comp an.continuous
  apply integral_mono_ae ((i.jac_continuous.mul ct).continuousOn.integrableOn_compact cp)
    ((continuous_const.mul ct).continuousOn.integrableOn_compact cp)
  filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
  have xm : x ∈ cutBox d := ⟨⟨hx.1.1,hx.1.2.trans hd.le⟩,hx.2⟩
  have le : boxJac cartEquiv i.tube x ≤ C := (le_abs_self _).trans
    ((bd x xm).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  exact mul_le_mul_of_nonneg_right le (nonneg _)

end Persist

end PlasmaLean.Circular.Construction.Flow
