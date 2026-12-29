/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionTest

/-! # Full-space momentum measurements for one transported population -/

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


open PhaseMoment
namespace ReactionLaw

variable {W : Set Space} {k : ℝ} {u : Cuts.Capped W}
    {f S : PhaseMoment.Field ℝ} {h : Space → ℝ}

/-- Representatives from the full six-species distribution may replace
the ones used in constructing the capped solution. -/
theorem uncap (p : 0 < k) (c : ContDiff ℝ ∞ h)
    (r : Represents u.R f (pull k k⁻¹ u.f)) (s : Represents u.R S (pull k (k⁻¹^2) u.S)) :
    Full (region k W) (k*10) (Cuts.part f h)
      (Cuts.forcing f S (pull k k⁻¹ u.A) (turn k u.Ω) h) (Cuts.transport f u.V h) := by
  refine full ?_ ?_ ?_ (major (u.parts c) k k⁻¹)
    (major (u.forces c) k (k⁻¹^2)) (major (u.flows c) k k⁻¹)
    (weak p (u.parts c) (u.forces c) (u.flows c) (u.law _ c))
  · intro t x
    filter_upwards [r t x] with z a
    by_cases m : z ∈ ball (0 : Space) u.R
    · simp only [Cuts.part,a,indicator_of_mem m,pull,smul_eq_mul]
      ring
    simp [Cuts.part,a,m]
  · intro t x
    filter_upwards [r t x,s t x] with z a b
    by_cases m : z ∈ ball (0 : Space) u.R
    · simp only [Cuts.forcing,a,b,indicator_of_mem m,pull,turn,map_smul,smul_eq_mul]
      ring
    simp [Cuts.forcing,a,b,m]
  · intro t x
    filter_upwards [r t x] with z a
    by_cases m : z ∈ ball (0 : Space) u.R
    · simp only [Cuts.transport,a,indicator_of_mem m,pull,smul_eq_mul,smul_smul]
      rw [mul_left_comm]
    simp [Cuts.transport,a,m]

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
