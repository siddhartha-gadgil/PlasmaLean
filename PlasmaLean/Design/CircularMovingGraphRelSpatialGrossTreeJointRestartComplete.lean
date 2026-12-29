/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPathLaw

/-! # A finite trajectory law with a conversion clock and full matching -/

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


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

/-- A complete law starts from J, joins only continuations of the
auxiliary clock and ends either by conversion or at the observation
horizon. Every visit is represented with its observed prefix. -/
structure Complete (D : Set Space) (y : SI.System W) (i : Fin 4) (a : State → ℝ)
    (J : Measure State) (F : Measure Book) (U : Fin 3 → I → Enlarged → ℝ)
    (r : Arc) (H : Measure Run) : Prop where
  excursions : Uniformized D y i a F U
  joined : Join.Joined (arcs F) start state J (lastPhase F a) H
  coherent : ∀ᵐ h ∂H, Coherent h
  final_arc : H.map (Prod.snd ∘ atEnd r) = stops F a
  prior : ∃ G : Kernel State Run, IsMarkovKernel G ∧
    readings r H = paired r G (arcs F) ∧ H.map (atEnd r) = paired r G (stops F a)
  compensator : ∀ {s v : ℝ} {T : Set Run}, MeasurableSet[clockHistory r s] T → v ≤ 10 →
    H (T ∩ finish ⁻¹' Ico s v) = ∫⁻ h in T, pathRisk a s v h ∂H

theorem Uniformized.complete (p : Uniformized D y i a F U)
    (l : (arcs F).map start = J + returned F a) :
    ∃ (r : Arc) (H : Measure Run), Complete D y i a J F U r H := by
  have : Nonempty Book := inferInstance
  have : Nonempty WienerTriple := inferInstance
  let r := Classical.arbitrary Arc
  obtain ⟨K,Q,k,c⟩ := p.chain l r
  exact ⟨r,Join.done state K Q,p,c.joined,c.coherent p,c.final_arc p,c.factor,
    fun h k => c.path_compensator p h k⟩

theorem Complete.ends (q : Complete D y i a J F U r Q) :
    Q.fst = weight (occupied D y i 0 10) a + sample D y i 10 :=
  q.joined.ends.trans q.excursions.last_phase

theorem Complete.mass (q : Complete D y i a J F U r Q) :
    Q univ = J univ := by
  rw [← q.joined.starts,Measure.map_apply Join.origin_meas MeasurableSet.univ,preimage_univ]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
