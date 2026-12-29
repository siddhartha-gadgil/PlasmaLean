/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyUnion

/-! # The thermal branch is exactly the fast outlet before the horizon -/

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

/-- A branch test on the fast book alone. No thermal coordinates are
needed to detect a conversion at the physical clock. -/
def finished (κ : ℝ) := fast ⁻¹' Dilated.converted κ

theorem finished_meas (κ : ℝ) : MeasurableSet (finished κ) :=
  (Dilated.converted_meas κ).preimage fast_meas

theorem finished_eq (p : 0 < κ) :
    finished κ = family ⁻¹' Genealogy.converted := by
  ext z
  exact mul_lt_mul_iff_right₀ p

theorem branch (p : 0 < κ) :
    l.events.restrict (finished κ) = l.joint.map Sum.inr := by
  have a : ∀ᵐ z ∂l.joint, z.2.1 ∈ Genealogy.converted := by
    have h : ∀ᵐ z ∂s₀.convertedPart, z ∈ Genealogy.converted :=
      ae_restrict_mem Genealogy.converted_meas
    rw [← l.previous] at h
    exact ae_of_ae_map measurable_snd.fst.aemeasurable h
  rw [events,Measure.restrict_add,Measure.restrict_map measurable_inl (finished_meas _),
    Measure.restrict_map measurable_inr (finished_meas _),finished_eq p]
  change (s₀.survivors.restrict Genealogy.converted).map Sum.inl +
    (l.joint.restrict ((Prod.fst ∘ Prod.snd) ⁻¹' Genealogy.converted)).map Sum.inr = _
  rw [Parents.survivors,Measure.restrict_restrict Genealogy.converted_meas,inter_compl_self,
    Measure.restrict_empty,Measure.map_zero,zero_add,Measure.restrict_eq_self_of_ae_mem a]

/-- A measurable thermal readout. It is used only on the converted
submeasure, so its value on survivors plays no role. -/
def ash : Chain → Book := Sum.elim Prod.fst (Prod.fst ∘ Prod.fst)

theorem ash_meas : Measurable ash := measurable_fst.sumElim measurable_fst.fst

theorem ash_law (p : 0 < κ) :
    MeasurePreserving ash (l.events.restrict (finished κ)) l.law := by
  refine ⟨ash_meas,?_⟩
  rw [l.branch p,Measure.map_map ash_meas measurable_inr]
  exact l.thermal_paths

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
