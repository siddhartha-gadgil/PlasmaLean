/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossArea

/-! # Jacobian, orientation and exact area of the physical sphere chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open MaxwellGroup.Kirchhoff Real
namespace IsotropicFlux

variable {t : ℝ} {φ : Space → ℝ}

open Gross

theorem inward_normal (u v : ℝ) :
    normal spherePoint (u,v) = (-sin (v/2)/2) • spherePoint (u,v) := by
  have m := (sphere_smooth.differentiable (by norm_num) (u,v)).hasFDerivAt
  have e : HasDerivAt (fun t : ℝ => (t,v)) ((1:ℝ),(0:ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have f : HasDerivAt (fun t : ℝ => (u,t)) ((0:ℝ),(1:ℝ)) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  have a : HasDerivAt (fun t => spherePoint (t,v)) (fderiv ℝ spherePoint (u,v) (1,0)) u :=
    HasFDerivAt.comp_hasDerivAt (l := spherePoint) u m e
  have b : HasDerivAt (fun t => spherePoint (u,t)) (fderiv ℝ spherePoint (u,v) (0,1)) v :=
    HasFDerivAt.comp_hasDerivAt (l := spherePoint) v m f
  have d : HasDerivAt (fun t : ℝ => t/2) (1/2) v := (hasDerivAt_id v).div_const 2
  have p := a.unique (hasDerivAt_space3
    ((hasDerivAt_cos u).const_mul (sin (v/2))) ((hasDerivAt_sin u).const_mul (sin (v/2)))
    (hasDerivAt_const u (cos (v/2))))
  have q := b.unique (hasDerivAt_space3 (d.sin.mul_const (cos u)) (d.sin.mul_const (sin u)) d.cos)
  rw [Gross.normal,p,q]
  ext i
  fin_cases i <;> simp [cross,crossProduct,spherePoint,cylPoint]
  · ring
  · ring
  linear_combination -sin (v/2) * cos (v/2) / 2 * sin_sq_add_cos_sq u

theorem jac_sphere {q : Gross.Angle} (i : q ∈ angles) :
    ‖normal spherePoint q‖ = sin (q.2/2)/2 := by
  have p : 0 ≤ sin (q.2/2) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith only [i.2.1]) (by linarith only [i.2.2])
  rw [inward_normal q.1 q.2,norm_smul,Gross.sphere_norm,mul_one,Real.norm_eq_abs,
    abs_div,abs_neg,abs_of_nonneg p,abs_of_pos two_pos]

end IsotropicFlux

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
