/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartEquation

/-! # An auxiliary source-only kinetic system with the same dynamics -/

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


/-- Multiply the distribution by exp(3t) on the pulse while keeping
the phase transport, Lorentz field and scattering unchanged. -/
def tilt (c : Cuts.Capped W) : Cuts.Capped W where
  R := c.R
  pos := c.pos
  M := c.M + Real.exp 30 * (4*c.M)
  nonneg := by have := c.nonneg; positivity
  f := scaled c.f
  S := raised c.f c.S
  A := c.A
  V := c.V
  Ω := c.Ω
  velocity := c.velocity
  density := (factor_meas.comp measurable_fst.fst).smul c.density
  source := (factor_meas.comp measurable_fst.fst).mul
    (c.source.add (measurable_const.mul c.density))
  acceleration := c.acceleration
  bd := scaled_bound c
  angular := c.angular
  law := fun _ p => scaled_equation c p

def system (y : SI.System W) : SI.System W where
  u := fun i => tilt (y.u i)
  E := y.E
  B := y.B
  ν := y.ν
  velocity := y.velocity
  acceleration := y.acceleration
  scattering := y.scattering

theorem clear (h : Clear c w) : Clear (tilt c) w := by
  intro t x l
  filter_upwards [h _ _ l] with v a
  exact show factor t * c.f t x v = 0 from by rw [a,mul_zero]

theorem plasma_scaled (y : SI.System W) (i : Fin 4) (z : State) :
    plasma (system y) i z = factor z.1 * plasma y i z := by
  simp only [plasma,density,part,system,tilt,scaled,smul_eq_mul,Pi.one_apply,one_mul]

theorem signed_scaled (y : SI.System W) (i : Fin 4) (z : State) :
    signed (system y) i z = factor z.1 * (signed y i z + 3 * plasma y i z) := by
  simp only [signed,plasma,density,part,system,tilt,raised,Pi.one_apply,one_mul]

theorem empty_initial {i : Fin 4} (z : SI.System W) (x : Space) :
    ((system z).u i).number 0 x = (z.u i).number 0 x := by
  simp only [Cuts.Capped.number,Cuts.Capped.moment,PhaseMoment.mean,part,system,tilt,
    scaled,smul_eq_mul,factor]
  norm_num

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
