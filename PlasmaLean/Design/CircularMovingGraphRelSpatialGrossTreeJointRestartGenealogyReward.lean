/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyShared

/-! # Observing the momentum carried by the conversion event -/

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
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

variable {φ : Space → ℝ}

/-- A payment determined by the actual thermal entry momentum, read
strictly after conversion. A survivor never receives a payment. -/
def payment (φ : Space → ℝ) (j : Duration κ) (z : Extended) :=
  if endTime κ z.2.1.1 < j.val then φ (after z) else 0

def reward (φ : Space → ℝ) (j : Duration κ) : Chain → ℝ :=
  Sum.elim (fun _ => 0) (payment φ j)

theorem reward_adapted (p : 0 < κ) (m : Measurable φ) :
    StronglyAdapted (filtration p) (reward φ) := by
  intro j
  have q : Measurable[Tags.past Redrawn (instantAt p j)] (Prod.snd : Extended → Redrawn) :=
    @measurable_snd _ _ (enlargedPast (instantAt p j)) _
  have h : Measurable[Tags.past Redrawn (instantAt p j)] after :=
    ((initialPhase_known _).comp (Tags.left Redrawn _)).snd.snd
  have g : Measurable[Tags.past Redrawn (instantAt p j)] (payment φ j) :=
    Measurable.ite (measurableSet_lt ((endTime_meas _).comp q.fst.fst) measurable_const)
      (m.comp h) measurable_const
  apply Measurable.stronglyMeasurable
  intro A a
  have c : Measurable[history WithNeutron p j] (fun _ : Family => (0:ℝ)) := measurable_const
  refine ⟨c a,g a,?_⟩
  intro z e
  change payment φ j z ∈ A ↔ 0 ∈ A
  rw [payment,ite_eq_right (not_lt.mpr e)]

theorem momentum_law :
    MeasurePreserving (fun z => (z.2.1,after z)) l.joint (s₀.convertedPart.prod b.ash.law) :=
  ⟨measurable_snd.fst.prodMk after_meas,l.momentum⟩

theorem payment_integrable (q : Begun σ F U r Q)
    (h : Integrable φ b.ash.law) (j : Duration κ) :
    Integrable (payment φ j) l.joint := by
  have := s₀.finite q
  have : IsFiniteMeasure s₀.convertedPart := by unfold Parents.convertedPart; infer_instance
  have d := h.comp_snd s₀.convertedPart
  have i : Integrable (fun z => φ (after z)) l.joint :=
    (l.momentum_law.integrable_comp d.aestronglyMeasurable).mpr d
  have a : MeasurableSet {z : Extended | endTime κ z.2.1.1 < j.val} :=
    measurableSet_lt ((endTime_meas _).comp measurable_snd.fst.fst) measurable_const
  exact i.indicator a

theorem reward_integrable (q : Begun σ F U r Q)
    (h : Integrable φ b.ash.law) (j : Duration κ) :
    Integrable (reward φ j) l.events := by
  apply integrable_add_measure.mpr
  exact ⟨Timeline.left_embed.integrable_map_iff.mpr (integrable_zero _ _ _),
    Timeline.right_embed.integrable_map_iff.mpr (l.payment_integrable q h j)⟩

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
