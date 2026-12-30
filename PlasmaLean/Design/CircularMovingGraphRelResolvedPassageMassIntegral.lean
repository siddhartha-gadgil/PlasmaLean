/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassSample

/-! # Dilation factor for weighted occupation in a protected collar -/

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


theorem phase_meas {k : Preparation} (x : Zone k c 1) (i : Fin 4)
    {U : Set Space} (u : MeasurableSet U) :
    Measurable (fun t => Gross.phase x i t U) := by
  simp only [Gross.phase,withDensity_apply _ u]
  exact (Gross.density_cont x i).measurable.ennreal_ofReal.lintegral_prod_right'

theorem weighted_occupation (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (l : 0 < ℓ) (m : MeasurableSet A) {U : Set Space}
    (u : MeasurableSet U)
    (q : Gross.region A ℓ ⊆ protectedSI v W w Λ) (g : Gross.region A ℓ ⊆ D)
    (f : Space → ℝ≥0∞) (mf : Measurable f) (i : Fin 4) :
    (∫⁻ s, test A ℓ U f s ∂occupied D r.system i 0 10) =
      (ENNReal.ofReal (ℓ^3) * ∫⁻ z in A, f z) * ∫⁻ t in I, Gross.phase x i t U := by
  rw [Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ (test_meas l m u mf),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=10) (μ:=volume)),
    ← lintegral_const_mul _ (phase_meas x i u)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact sample_eq r h l m u q g f mf i ht

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
