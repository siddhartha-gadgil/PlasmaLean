/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassPositive

/-! # Dilation of a localized observed weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage


theorem region_eq (h : 0 < ℓ) (A : Set Space) :
    Gross.region A ℓ = (fun z : Space => ℓ⁻¹ • z) ⁻¹' A := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [inv_smul_smul₀ h.ne'] using hx
  intro hz
  exact ⟨ℓ⁻¹ • z,hz,smul_inv_smul₀ h.ne' z⟩

theorem region_meas (h : 0 < ℓ) (m : MeasurableSet A) :
    MeasurableSet (Gross.region A ℓ) := by
  rw [region_eq h]
  exact m.preimage ((measurable_const (a:=ℓ⁻¹)).smul measurable_id)

theorem weighted_region (h : 0 < ℓ) (m : MeasurableSet A) (f : Space → ℝ≥0∞)
    (mf : Measurable f) :
    (∫⁻ z in Gross.region A ℓ, f (ℓ⁻¹ • z)) =
      ENNReal.ofReal (ℓ^3) * ∫⁻ z in A, f z := by
  have p : Measurable (fun z : Space => ℓ⁻¹ • z) := (measurable_const (a:=ℓ⁻¹)).smul measurable_id
  rw [← lintegral_indicator (region_meas h m),region_eq h,← lintegral_indicator m]
  have a := lintegral_map (μ:=volume) (mf.indicator m) p
  rw [Measure.map_addHaar_smul volume (inv_ne_zero h.ne'),lintegral_smul_measure] at a
  have d : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [d,inv_pow,inv_inv,abs_of_pos (pow_pos h _)] at a
  refine Eq.trans ?_ a.symm
  apply lintegral_congr
  intro z
  simp [Set.indicator]

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
