/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTest

/-! # The exponentially rescaled weak relativistic phase equation -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


theorem scaled_equation (c : Cuts.Capped W) (p : ContDiff ℝ ∞ h) :
    PhaseMoment.Equation W c.R (part (scaled c.f) h)
      (Cuts.forcing (scaled c.f) (raised c.f c.S) c.A c.Ω h)
      (Cuts.transport (scaled c.f) c.V h) := by
  have l : part (scaled c.f) h = scaled (part c.f h) := by
    funext t x v
    simp only [part,scaled,smul_eq_mul]
    ring
  have k : Cuts.forcing (scaled c.f) (raised c.f c.S) c.A c.Ω h =
      raised (part c.f h) (Cuts.forcing c.f c.S c.A c.Ω h) := by
    funext t x v
    simp only [Cuts.forcing,scaled,raised,part,smul_eq_mul]
    ring
  have b : Cuts.transport (scaled c.f) c.V h = scaled (Cuts.transport c.f c.V h) := by
    funext t x v
    simp only [Cuts.transport,scaled,smul_eq_mul,smul_smul]
    rw [mul_left_comm]
  rw [l,k,b]
  intro g j m a u e v d
  have w := c.law _ p g j m a (0:ℝ) (by norm_num)
  have s := timed_test (c.forces p) (show Continuous (scalar g) from
    j.continuous.smul continuous_const) m.smul_right
  have t := timed_test (c.flows p) (j.continuous_fderiv (by simp)) (m.fderiv ℝ)
  simp_rw [scaled_test,raised_test (c.parts p) (c.forces p) j.continuous m]
  refine (integrate_factor (s.add t) w e d).trans ?_
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem scaled_bound (c : Cuts.Capped W) (t : ℝ) (x : Space) :
    let C := c.M + Real.exp 30 * (4*c.M)
    ∀ᵐ v ∂PhaseMoment.cap c.R, scaled c.f t x v ∈ Icc 0 C ∧
      ‖raised c.f c.S t x v‖ ≤ C ∧ ‖c.A t x v‖ ≤ C := by
  intro C
  filter_upwards [c.bd t x] with v d
  have e := c.nonneg
  have a : c.M ≤ C := le_add_of_nonneg_right (by positivity)
  have r : Real.exp 30 * (4*c.M) ≤ C := le_add_of_nonneg_left e
  have b := (factor_pos t).le
  refine ⟨⟨mul_nonneg b d.1.1,?_⟩,?_,d.2.2.trans a⟩
  · exact (mul_le_mul (factor_bound t) (d.1.2.trans (by linarith)) d.1.1
      (Real.exp_pos _).le).trans r
  rw [raised,norm_mul,Real.norm_of_nonneg b]
  refine (mul_le_mul (factor_bound t) ?_ (norm_nonneg _) (Real.exp_pos _).le).trans r
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),Real.norm_of_nonneg d.1.1]
  linarith [d.1.2,d.2.1]

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
