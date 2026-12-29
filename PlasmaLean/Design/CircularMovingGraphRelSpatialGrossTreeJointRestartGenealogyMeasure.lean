/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogySections

/-! # All marginal trajectory measures of one physical event law -/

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

def physical (κ : ℝ) := (κ^2).toNNReal • l.events

theorem physical_finite (q : Begun σ F U r Q) (κ : ℝ) : IsFiniteMeasure (l.physical κ) := by
  have := l.events_finite q
  unfold physical
  infer_instance

theorem physical_ae (κ : ℝ) : ae (l.physical κ) ≤ ae l.events :=
  (Measure.smul_absolutelyContinuous (c:=((κ^2).toNNReal : ℝ≥0∞))).ae_le

theorem physical_family (κ : ℝ) :
    MeasurePreserving family (l.physical κ) (s₀.physical κ) := by
  refine ⟨family_meas,?_⟩
  rw [physical,Measure.map_smul _ family_meas.aemeasurable,l.family_law.map_eq]
  rfl

theorem physical_fast (q : Begun σ F U r Q) (κ : ℝ) :
    MeasurePreserving fast (l.physical κ) (Dilated.law κ Q) :=
  (s₀.physical_fst q κ).comp (l.physical_family κ)

theorem physical_parents (κ : ℝ) :
    MeasurePreserving parents (l.physical κ) ((κ^2).toNNReal • σ.triple) :=
  (show MeasurePreserving Prod.snd (s₀.physical κ) _ from
    ⟨measurable_snd,s₀.physical_triple κ⟩).comp (l.physical_family κ)

theorem physical_branch (p : 0 < κ) :
    (l.physical κ).restrict (finished κ) = ((κ^2).toNNReal • l.joint).map Sum.inr := by
  rw [physical,Measure.restrict_smul,l.branch p,Measure.map_smul _ measurable_inr.aemeasurable]

theorem physical_ash (p : 0 < κ) :
    MeasurePreserving ash ((l.physical κ).restrict (finished κ)) (Dilated.population κ l.law) := by
  refine ⟨ash_meas,?_⟩
  rw [physical,Measure.restrict_smul,Measure.map_smul _ ash_meas.aemeasurable,(l.ash_law p).map_eq]
  rfl

theorem physical_mass (q : Begun σ F U r Q) (κ : ℝ) :
    (l.physical κ).real univ = κ^2 * Q.real univ := by
  rw [← Dilated.mass,← (l.physical_fast q κ).map_eq]
  simp only [Measure.real_def,Measure.map_apply fast_meas .univ,preimage_univ]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
