/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyThermal

/-! # Thermal weak SDE after revealing the incoming histories -/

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


def joint := tagged l.law l.kernel

theorem finite : IsFiniteMeasure l.joint :=
  let _ := l.thermal.finite
  let _ := l.markov
  tagged_finite l.law l.kernel

theorem paths : l.joint.map Prod.fst = enlargedLaw l.law :=
  let _ := l.thermal.finite
  let _ := l.markov
  tagged_fst

theorem thermal_paths : l.joint.map (Prod.fst ∘ Prod.fst) = l.law := by
  rw [← Measure.map_map measurable_fst measurable_fst,l.paths,l.thermal.projection]

theorem previous : l.joint.map (Prod.fst ∘ Prod.snd) = s₀.convertedPart := by
  rw [← Measure.map_map measurable_fst measurable_snd]
  exact l.prior ▸ Measure.fst_prod

theorem complete : l.joint.map (Prod.fst ∘ Prod.snd) + s₀.survivors = s₀.joint := by
  rw [l.previous,s₀.split]

theorem inherited {R : Family → Prop} (h : ∀ᵐ x ∂s₀.joint, R x) :
    ∀ᵐ z ∂l.joint, R z.2.1 := by
  have v : ∀ᵐ x ∂s₀.convertedPart, R x := ae_restrict_of_ae h
  rw [← l.previous] at v
  exact ae_of_ae_map measurable_snd.fst.aemeasurable v

/-- The complete D,T,neutron and fast-helium histories and the redrawn
momentum may be revealed before any thermal increments. -/
theorem conditional : Tags.Conditional y 3 l.driver l.joint :=
  let _ := l.markov
  Tags.conditional l.thermal

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
