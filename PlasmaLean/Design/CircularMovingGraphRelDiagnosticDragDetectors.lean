/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragMixture

/-! # Constructing detectors for jointly measurable reconstructed energies -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {t τ c : ℝ} {e : X → ℝ} {E : X → ℝ → ℝ}

theorem detector_of_error (m : Measurable (Function.uncurry E))
    (r : ∀ᵐ x ∂μ, ∀ u ∈ Ico 0 t, |E x u - energy τ c (e x) u| ≤ 200) :
    Detector (μ:=μ) τ c t e E := by
  refine ⟨m,?_⟩
  filter_upwards [r] with x h
  exact ⟨m.comp (measurable_const.prodMk measurable_id),h⟩

theorem perfect (m : Measurable e) :
    Detector (μ:=μ) τ c t e (fun x => energy τ c (e x)) := by
  refine ⟨?_,ae_of_all _ fun _ => exact_resolution⟩
  change Measurable (fun p : X × ℝ => energy τ c (e p.1) p.2)
  unfold energy speedCube
  exact Measurable.pow_const (by fun_prop) _

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
