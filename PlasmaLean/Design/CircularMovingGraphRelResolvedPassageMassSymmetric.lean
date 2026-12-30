/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassReflect

/-! # Reflection symmetry of samples and occupation on the protected core -/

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


theorem reflect_sample (r : Measurement d) (h : d.Preserved y r.cells)
    (D : Set Space) (i : Fin 4) {t : ℝ} (ht : t ∈ I)
    {f : Gross.Tree.Kinetic.State → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ s, f (reflect (protectedSI v W w Λ) s) ∂Gross.Tree.Kinetic.sample D r.system i t) =
      ∫⁻ s, f s ∂Gross.Tree.Kinetic.sample D r.system i t := by
  have m : Measurable (fun s => f (reflect (protectedSI v W w Λ) s)) :=
    mf.comp (reflect_meas protectedSI_open.measurableSet)
  rw [Crossing.snapshot _ _ _ _ m,Crossing.snapshot _ _ _ _ mf]
  apply lintegral_congr
  intro z
  by_cases p : z ∈ protectedSI v W w Λ
  · rw [r.phase_quiet h ht p i]
    have q : Measurable (fun p => f (t,z,p)) :=
      mf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    simpa only [reflect,ite_eq_left p] using even_phase x i t q
  simp [reflect,p]

theorem symmetric (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (i : Fin 4) :
    MeasurePreserving (reflection (protectedSI v W w Λ) protectedSI_open.measurableSet)
      (occupied D r.system i 0 10) (occupied D r.system i 0 10) := by
  have p : Measurable (reflect (protectedSI v W w Λ)) :=
    reflect_meas protectedSI_open.measurableSet
  refine ⟨p,Measure.ext_of_lintegral _ ?_⟩
  intro f mf
  have m : Measurable (fun s => f (reflect (protectedSI v W w Λ) s)) := mf.comp p
  change (∫⁻ s, f s ∂Measure.map (reflect (protectedSI v W w Λ))
    (occupied D r.system i 0 10)) = _
  rw [lintegral_map mf p,Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ m,
    Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ mf]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact reflect_sample r h D i (Ioc_subset_Icc_self ht) mf

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
