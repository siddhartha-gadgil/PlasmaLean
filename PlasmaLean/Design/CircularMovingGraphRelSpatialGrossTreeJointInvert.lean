/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutron

/-! # Transferring capped densities under the positive dilation -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


theorem cap_inverse (p : 0 < a) {P : Space → Prop}
    (h : ∀ᵐ z ∂PhaseMoment.cap R, P z) :
    ∀ᵐ z ∂PhaseMoment.cap (a*R), P (a⁻¹ • z) := by
  have q : QuasiMeasurePreserving (fun z : Space => a⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero p.ne')
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [q.ae (ae_restrict_iff' measurableSet_ball |>.mp h)] with z hz k
  apply hz
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    inv_mul_lt_iff₀ p]
  exact mem_ball_zero_iff.mp k

theorem scale_bd (p : 0 < a) (u : Cuts.Capped W) (t : ℝ) (x : Space) :
    ∀ᵐ v ∂PhaseMoment.cap (a*u.R),
      dilated a u.f t x v ∈ Icc 0 ((a^3)⁻¹ * u.M) ∧
      ‖dilated a u.S t x v‖ ≤ (a^3)⁻¹ * u.M := by
  have j : 0 ≤ (a^3)⁻¹ := by positivity
  filter_upwards [cap_inverse p (u.bd t x)] with v e
  rw [dilated,dilated,norm_smul,Real.norm_of_nonneg j]
  exact ⟨⟨mul_nonneg j e.1.1,mul_le_mul_of_nonneg_left e.1.2 j⟩,
    mul_le_mul_of_nonneg_left e.2.1 j⟩

theorem scale_clear (p : 0 < a) {u : Cuts.Capped W} {w : ℝ → Space → Mild.Cell}
    (h : Clear u w) (t : ℝ) (x : Space) (z : w t (Spatial.back x) = 0) :
    ∀ᵐ v ∂PhaseMoment.cap (a*u.R), dilated a u.f t x v = 0 := by
  filter_upwards [cap_inverse p (h t x z)] with v e
  rw [dilated,e,smul_zero]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
