/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartCohort

/-! # An auxiliary source-only law for every observed fast-alpha population -/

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


/-- Constant-rate candidates can be generated on paths which survive
to the pulse end before truncation. Discounted auxiliary entries are
precisely the original reactions plus the required restart flux. -/
theorem Record.restart_alpha (rec : d.Record p o draw E₀ B₀ Z F r) (pos : 0 ≤ α 4)
    (u : FourTracks p.E r.system d.a.p P r.cells α) :
    ∃ X U, Restart.Cohort p.E u.aSystem 3 (conversion d.a.p r.cells) X U ∧
      (Restart.paths X).map initialPhase =
        (reactions p.E r.system d.a.p P r.cells).map (read Rel.Kernel.Local.alpha) +
          Restart.restarts p.E u.aSystem 3 (conversion d.a.p r.cells) := by
  have a := p.labels.cuts.reg_E
  have g := Distributed.cells r
  have h : Enclosed p.E (Restart.system u.aSystem) 3 :=
    rec.slot_enclosed (Restart.clear u.chargedEq.clear)
  obtain ⟨X,U,l⟩ := slot_sde h pos (fun v => congrFun u.spin ‖v‖)
  have q := Restart.cohort a (conversion_meas g d.a.p)
    (fun z => (conversion_bounds g d.a.p z).2)
    (u.chargedEq.alpha_nonneg (z:=u.aSystem) g a) l (no_initial_fast u)
  refine ⟨X,U,q,?_⟩
  rw [q.entries,alpha_map g r.certified.thermal u.chargedEq]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
