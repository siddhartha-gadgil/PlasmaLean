/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointJoinAlpha

/-! # The physical four-way meeting on a single spacetime mark -/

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


def deuteron (z : Quadruple) : Book := z.1.1.1.2.1

def triton (z : Quadruple) : Book := z.1.1.2.1

def neutral (z : Quadruple) : Book := z.1.2.1

def helium (z : Quadruple) : Book := z.2.1.1

/-- The two incident paths end at the same collision at which the
two outgoing paths begin. All four momenta are in physical units.
Both products have strictly positive remaining time on their tracks. -/
def Meeting (z : Quadruple) :=
  let x := markOf z.1
  0 < x.1 ∧ x.1 < 10 ∧
  (entryState (deuteron z)).1 < x.1 ∧ (exitState (deuteron z)).1 = x.1 ∧
  (entryState (triton z)).1 < x.1 ∧ (exitState (triton z)).1 = x.1 ∧
  (entryState (neutral z)).1 = x.1 ∧ (exitState (neutral z)).1 = 10 ∧
  z.2.2.1 = x.1 ∧ x.1 < z.2.2.2 ∧ z.2.2.2 ≤ 10 ∧
  travel (deuteron z) x.1 = phaseD x ∧ travel (triton z) x.1 = phaseT x ∧
  unscale (travel (neutral z) x.1) = read Local.neutron x ∧
  travel (helium z) x.1 = read Local.alpha x

theorem terminated_length (d : Regular D) (p : WeakSDE D y i F U) :
    ∀ᵐ z ∂terminated F, (entryState z.1).1 < (exitState z.1).1 := by
  have e := duration d p.toProcess
  rw [← p.projection] at e
  exact ae_restrict_of_ae ((ae_of_ae_map measurable_fst.aemeasurable e).mono
    fun _ h => h.2.1)

theorem Participants.times (j : Participants X Y m J) (d : Regular D)
    (p : WeakSDE D y 0 X U₀) (q : WeakSDE D y 1 Y U₁) :
    ∀ᵐ z ∂J, (entryState z.1.2.1).1 < (event z).1 ∧
      (exitState z.1.2.1).1 = (event z).1 ∧
      (entryState z.2.1).1 < (event z).1 ∧ (exitState z.2.1).1 = (event z).1 := by
  have k := terminated_length d p
  have l := terminated_length d q
  rw [← j.deuterium] at k
  rw [← j.tritium] at l
  filter_upwards [j.endpoints,ae_of_ae_map measurable_fst.snd.aemeasurable k,
    ae_of_ae_map measurable_snd.aemeasurable l] with z e u v
  have a : (exitState z.1.2.1).1 = (event z).1 := congrArg Prod.fst e.1.symm
  have b : (exitState z.2.1).1 = (event z).1 := congrArg Prod.fst e.2.symm
  exact ⟨u.trans_eq a,a,v.trans_eq b,b⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
