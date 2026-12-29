/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartUniform

/-! # A compensated excursion law for fast alphas -/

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

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}


open Kinetic Kinetic.Joint


/-- Each gross alpha population admits an exact uniformized excursion law.
Auxiliary restarts return at the same time, position and momentum in law.
These assertions concern one-step laws prior to concatenation. -/
theorem Record.uniformized_alpha (rec : d.Record p o draw E₀ B₀ Z F r) (pos : 0 ≤ α 4)
    (u : FourTracks p.E r.system d.a.p P r.cells α) :
    ∃ X U, Restart.Uniformized p.E u.aSystem 3 (conversion d.a.p r.cells) X U ∧
      (Restart.arcs X).map Restart.start =
        (reactions p.E r.system d.a.p P r.cells).map (read Rel.Kernel.Local.alpha) +
          (Restart.acts X (Restart.recycle (conversion d.a.p r.cells))).map Restart.state ∧
      (Restart.acts X (conversion d.a.p r.cells)).map Restart.state =
        slowed p.E u.aSystem d.a.p r.cells := by
  obtain ⟨X,U,l,_⟩ := rec.restart_alpha pos u
  have g := Distributed.cells r
  have k := Restart.uniformize p.labels.cuts.reg_E l (conversion_meas g d.a.p)
    (conversion_bounds g d.a.p)
  refine ⟨X,U,k,?_,k.events⟩
  rw [k.renew,alpha_map g r.certified.thermal u.chargedEq]
end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
