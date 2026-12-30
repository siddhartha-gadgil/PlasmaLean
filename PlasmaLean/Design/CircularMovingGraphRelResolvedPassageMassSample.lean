/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassScale

/-! # Separation of an observed spatial test and a momentum cut on the protected core -/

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


def test (A : Set Space) (ℓ : ℝ) (U : Set Space) (f : Space → ℝ≥0∞)
    (s : Gross.Tree.Kinetic.State) :=
  if s.2.1 ∈ Gross.region A ℓ ∧ s.2.2 ∈ U then f (ℓ⁻¹ • s.2.1) else 0

variable {U : Set Space}

theorem test_meas (l : 0 < ℓ) (m : MeasurableSet A) (u : MeasurableSet U)
    {f : Space → ℝ≥0∞} (mf : Measurable f) : Measurable (test A ℓ U f) := by
  have a : Measurable (fun s : Gross.Tree.Kinetic.State => f (ℓ⁻¹ • s.2.1)) :=
    mf.comp ((measurable_const (a:=ℓ⁻¹)).smul measurable_snd.fst)
  exact a.ite (((region_meas l m).preimage measurable_snd.fst).inter
    (u.preimage measurable_snd.snd)) measurable_const

theorem sample_eq (r : Measurement d) (h : d.Preserved y r.cells)
    (l : 0 < ℓ) (m : MeasurableSet A) (u : MeasurableSet U)
    (q : Gross.region A ℓ ⊆ protectedSI v W w Λ) (g : Gross.region A ℓ ⊆ D)
    (f : Space → ℝ≥0∞) (mf : Measurable f) (i : Fin 4) {t : ℝ} (ht : t ∈ I) :
    (∫⁻ s, test A ℓ U f s ∂Gross.Tree.Kinetic.sample D r.system i t) =
      (ENNReal.ofReal (ℓ^3) * ∫⁻ z in A, f z) * Gross.phase x i t U := by
  have a : Measurable (fun z : Space => f (ℓ⁻¹ • z)) :=
    mf.comp ((measurable_const (a:=ℓ⁻¹)).smul measurable_id)
  rw [Crossing.snapshot _ _ _ _ (test_meas l m u mf),← weighted_region l m f mf,
    ← lintegral_mul_const _ a,← Measure.restrict_restrict_of_subset g,
    ← lintegral_indicator (region_meas l m)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ Gross.region A ℓ
  · rw [r.phase_quiet h ht (q hz) i,indicator_of_mem hz,
      ← lintegral_indicator_const u]
    apply lintegral_congr
    intro p
    simp [test,hz,Set.indicator]
  simp [test,hz]

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
