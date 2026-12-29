/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAsh

/-! # One conversion mark in the completed fast path and the thermal book -/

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

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


/-- The two charged products touch at a single lab position and time.
The momentum on the thermal side is the drawn ash momentum. -/
def Contact (z : Extended) : Prop :=
  let a := z.2.1
  let v := terminal a
  Encounter a ∧ (markOf a.2).1 < v.1 ∧ v.1 < 10 ∧ travel a.1 v.1 = v ∧
    entryState z.1.1 = (v.1,v.2.1,z.2.2) ∧ travel z.1.1 v.1 = (v.1,v.2.1,z.2.2) ∧
    (exitState z.1.1).1 = 10

theorem started_eq : started l.law = enlargedLaw l.law :=
  Measure.restrict_eq_self_of_ae_mem l.starts

theorem activation (q : Begun σ F U r Q) (d : Regular D) :
    ∀ᵐ z ∂l.joint, Contact z := by
  have x := birth_contact d l.thermal
  rw [l.started_eq] at x
  have j := x.and l.ends
  rw [← l.paths] at j
  filter_upwards [l.contact,l.inherited (s₀.encounter q d),
    ae_of_ae_map measurable_fst.aemeasurable j] with z h c e
  change entryState z.1.1 = ((terminal z.2.1).1,(terminal z.2.1).2.1,z.2.2) at h
  change (0 < (entryState z.1.1).1 ∧ (entryState z.1.1).1 < (exitState z.1.1).1 ∧
    (exitState z.1.1).1 ≤ 10 ∧ travel z.1.1 (entryState z.1.1).1 = entryState z.1.1) ∧ _ at e
  have m := e.2
  rw [h,m] at e
  exact ⟨c,c.2.2.2.1,e.1.2.1,c.2.1.2.2.2.2,h,e.1.2.2.2,m⟩

def before (z : Family) := (terminal z).2.2
def after (z : Extended) := (entryState z.1.1).2.2

theorem before_meas : Measurable before := terminal_meas.snd.snd
theorem after_meas : Measurable after := (entry_meas.comp measurable_fst.fst).snd.snd

/-- The actual thermal entry momentum is independent of all histories
through conversion, under the submeasure of completed conversions. -/
theorem momentum :
    l.joint.map (fun z => (z.2.1,after z)) = s₀.convertedPart.prod b.ash.law := by
  refine Eq.trans (Measure.map_congr ?_) l.prior
  filter_upwards [l.contact] with z h
  exact Prod.ext rfl (congrArg (fun x : State => x.2.2) h)

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
