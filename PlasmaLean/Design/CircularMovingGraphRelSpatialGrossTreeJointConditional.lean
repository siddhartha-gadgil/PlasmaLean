/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestart

/-! # Conditional laws of the measured alpha population and its birth marginal -/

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

variable {N : Measure WithNeutron} {X Y V : Measure Book} {J : Measure Linked}
    {μ : Measure Renewal.Piece} {Q : Measure Quadruple} {m : Measure Mark}
    {U₀ U₁ : Fin 3 → I → Enlarged → ℝ}


theorem AlphaHistories.post (h : AlphaHistories D z b w F U μ) :
    fastBorn μ = μ.restrict Renewal.post := by
  unfold fastBorn
  apply Measure.restrict_congr_set
  filter_upwards [h.motions] with x hx
  change 0 < (Renewal.launch x).1 ↔ 0 < x.2.1
  rw [hx.start]

theorem pieces_restarted (d : Regular D) (g : Operation.Cells P M L w)
    (p : WeakSDE D z 3 F U) (b : Calibrated) :
    Restarted z 3 U (pieces z b w F) := by
  have m := hazard_meas z 3 (conversion_meas g b)
  exact restarted d p m (hazard_bound z 3 (fun x => (conversion_bounds g b x).2)) 30

/-- Conditional identities hold on the entire alpha population and
on its marginal in the common four-track law. For the latter, the
conditioning events observe the launched alpha piece and its driver. -/
def FourTracks.conditional {α : Fin 6 → ℝ} (s : FourTracks D y b P w α) :=
  Restarted s.aSystem 3 s.aDriver s.alphas ∧
    Restarted s.aSystem 3 s.aDriver (s.joint.map Prod.snd)

theorem FourTracks.restarted {α : Fin 6 → ℝ} (s : FourTracks D y b P w α)
    (d : Regular D) (g : Operation.Cells P M L w)
    (k : s.alphas = pieces s.aSystem b w s.aLaw) : s.conditional := by
  have j : Restarted s.aSystem 3 s.aDriver s.alphas := by
    rw [k]
    exact pieces_restarted d g s.fast b
  refine ⟨j,?_⟩
  rw [s.alphaPaths.paths,s.histories.post]
  exact j.post

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
