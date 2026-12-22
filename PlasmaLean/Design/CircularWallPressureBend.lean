/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAcceleration
public import PlasmaLean.Design.CircularWallShape

/-! # The outward pressure derivative in the signed normal convention -/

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

theorem pressure_bend {K N : Map3} {U : Plane → Plane} {X : Space → Space}
    (ak : AnalyticOnNhd ℝ K univ) (au : AnalyticOnNhd ℝ U univ)
    {z : Plane} {Ω : Set Space} (vx : VacuumField Ω X) (hz : K z ∈ Ω)
    (vel : ∀ q, fderiv ℝ K q (U q) = X (K q))
    (normal : ∀ v, inner ℝ (fderiv ℝ K z v) (N z) = 0) :
    HasDerivAt (fun r : ℝ => ‖X (K z + r • (-N z))‖^2 / 2) (-bend K N U z) 0 := by
  let p := fun r : ℝ => K z + r • (-N z)
  have path : HasDerivAt p (-N z) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).smul_const (-N z)).const_add (K z))
  have eq : p 0 = K z := by simp [p]
  have dx := vx.differentiableAt hz
  have dp : HasFDerivAt X (fderiv ℝ X (K z)) (p 0) := eq.symm ▸ dx.hasFDerivAt
  have h := ((dp.comp_hasDerivAt 0 path).norm_sq.div_const 2)
  have sym := inner_apply_symm_of_curlOp_eq_zero (L := fderiv ℝ X (K z))
    (vx.curl_eq_zero _ hz) (N z) (X (K z))
  rw [← acceleration_bend ak au dx vel normal,← sym]
  simp only [Function.comp_apply,eq,map_neg,inner_neg_right] at h
  convert h using 1
  rw [real_inner_comm (X (K z))]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
