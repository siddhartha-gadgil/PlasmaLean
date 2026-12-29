/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSurvive

/-! # Attach entire outgoing Brownian histories to a common mark -/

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


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


variable {M L : ℝ} {D : Set Space} {y z : SI.System W} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}


variable {X : Type} [MeasurableSpace X] {m : Measure X} {o : X → State}
    {Q : Measure (X × Enlarged)}

/-- A projection-preserving extension by full daughter histories.
Each start agrees pointwise almost surely with its given event. -/
structure StartsAt (m : Measure X) (F : Measure Book) (o : X → State)
    (Q : Measure (X × Enlarged)) : Prop where
  finite : IsFiniteMeasure Q
  previous : Q.map Prod.fst = m
  paths : Q.map Prod.snd = started F
  contact : ∀ᵐ z ∂Q, o z.1 = entryState z.2.1

theorem attach_start [IsFiniteMeasure m]
    (d : Regular D) (p : WeakSDE D y i F U) (l : Measurable o)
    (k : m.map o = created D y i) :
    ∃ Q, StartsAt m F o Q := by
  have := p.finite
  have : IsFiniteMeasure (started F) := by unfold started; infer_instance
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  obtain ⟨Q,a,b,c,e⟩ := join l (entry_meas.comp measurable_fst)
    (k.trans (started_entry d p).symm)
  exact ⟨Q,a,b,c,e⟩

/-- A birth joins the actual moving path for a strictly positive duration. -/
theorem StartsAt.depart (j : StartsAt m F o Q) (d : Regular D) (p : WeakSDE D y i F U) :
    ∀ᵐ z ∂Q, 0 < (o z.1).1 ∧ (o z.1).1 < (exitState z.2.1).1 ∧
      (exitState z.2.1).1 ≤ 10 ∧ travel z.2.1 (o z.1).1 = o z.1 := by
  have h := birth_contact d p
  rw [← j.paths] at h
  filter_upwards [j.contact,ae_of_ae_map measurable_snd.aemeasurable h] with z k v
  rw [k]
  exact v

theorem StartsAt.survives (j : StartsAt m F o Q) (p : WeakSDE D y i F U)
    (h : removed D y i = 0) :
    ∀ᵐ z ∂Q, (exitState z.2.1).1 = 10 := by
  have a : ∀ᵐ z ∂started F, (exitState z.1).1 = 10 :=
    ae_restrict_of_ae (Joint.survives p h)
  rw [← j.paths] at a
  exact ae_of_ae_map measurable_snd.aemeasurable a

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
