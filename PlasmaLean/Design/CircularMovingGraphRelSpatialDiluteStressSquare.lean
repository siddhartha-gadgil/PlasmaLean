/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIntegrable

/-! # Every stress component referred to the new pressure unit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


variable {k D K : ℝ} {f : Space → ℝ}

theorem scalar_square (p : 0 < k) (pd : 0 < D)
    (u : SquareBound univ D K f) :
    let g := fun z => k⁻¹ * f (back k z)
    MemLp g 2 volume ∧
    (∫ z, ‖g z‖^2) / (k*D)^3 ≤ K / D / k^2 := by
  intro g
  have h := (WallLinear.Dilated.mem_back p MeasurableSet.univ u.1).const_smul k⁻¹
  rw [preimage_univ,Measure.restrict_univ] at h
  refine ⟨h,?_⟩
  have e : (∫ z, ‖g z‖^2) = k * ∫ z, ‖f z‖^2 := by
    simp only [g,back,norm_mul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr p.le)]
    rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
      (fun z => ‖f z‖^2) p.le,show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,
      smul_eq_mul]
    field_simp
  rw [e,show (k * ∫ z, ‖f z‖^2)/(k*D)^3 = (∫ z, ‖f z‖^2)/D^3/k^2 by field_simp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [setIntegral_univ] using u.2

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
