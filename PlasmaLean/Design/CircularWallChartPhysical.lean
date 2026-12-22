/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumShellEndpoints

/-! # A closed-shell pairing in cut coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem chart_physical {Q : BoxPoint → Space} (cq : ContDiff ℝ 1 Q)
    (inj : InjOn Q (openCell 1)) {B : Space → Space} {W : BoxPoint → BoxPoint}
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ Q p (W p) = boxJac cartEquiv Q p • B (Q p))
    (Y : Space → Space) :
    (∫ y in Q '' cutBox 1, inner ℝ (B y) (Y y)) = chartPair 1 Y Q W := by
  have sub : openCell 1 ⊆ cutBox 1 :=
    Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have op : IsOpen (openCell 1) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  rw [setIntegral_congr_set (seam_null (fun _ _ => cq.contDiffAt)),
    cell_change cart_preserves op.measurableSet (fun p _ => cq.differentiable one_ne_zero p) inj,
    chartPair_open]
  refine setIntegral_congr_fun op.measurableSet ?_
  intro p hp
  dsimp only
  rw [ref p (sub hp),real_inner_smul_right,real_inner_comm]

end Persist

end PlasmaLean.Circular.Construction.Flow
