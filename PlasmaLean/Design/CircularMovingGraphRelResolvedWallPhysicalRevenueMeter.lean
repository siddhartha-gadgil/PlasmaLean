/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueRates
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatMeter

/-! # Integrability and monotonicity of all-space power meters -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

variable (r : Physical d L hi α K) {B : ℝ}

theorem meter_interval (m : Operation.Meter b.P (b.P.A + 10 * b.N) L B G)
    (ht : t ∈ Icc 0 10) (U : Set Space) :
    IntervalIntegrable (fun s => ∫ z in U, G (r.cells s z)) volume 0 t := by
  have p : volume (U ∩ window b Λ) ≠ ⊤ :=
    ne_top_of_le_ne_top (window_finite b d.length) (measure_mono inter_subset_right)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine ((meter_time r.packed_cells m p).mono_set (Icc_subset_Icc_right ht.2)).congr ?_
  filter_upwards with u
  exact (trim_actual r _ u m.vacuum).symm

theorem meter_space (m : Operation.Meter b.P (b.P.A + 10 * b.N) L B G) (t : ℝ) :
    Integrable (fun z => G (r.cells t z)) := by
  obtain ⟨F,c,a⟩ := m.extension
  have i := (integrable_indicator_iff (window_meas b Λ)).mpr
    (integrableOn_const (C:=B) (window_finite b d.length))
  have e : StronglyMeasurable (fun z => G (r.cells t z)) := by
    simp_rw [← fun z => a _ (r.packed_cells.packed t z)]
    exact c.comp_stronglyMeasurable
      (r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id))
  apply i.mono' e.aestronglyMeasurable
  filter_upwards with z
  have k := m.bound _ (r.packed_cells.packed t z)
  rw [Real.norm_of_nonneg k.1]
  by_cases p : z ∈ window b Λ
  · rw [indicator_of_mem p]
    exact k.2
  rw [indicator_of_notMem p,r.traces.spatial _ _ (fun j => p (Or.inl j)),m.vacuum]

theorem burn_mono (s : U ⊆ D) (ht : t ∈ Icc 0 10) :
    Stability.burn v.a.p b.P r.cells U t ≤ Stability.burn v.a.p b.P r.cells D t := by
  have g := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  refine intervalIntegral.integral_mono_on ht.1 (meter_interval r g ht U)
    (meter_interval r g ht D) ?_
  intro w _
  exact integral_mono_measure (Measure.restrict_mono s le_rfl)
    (ae_of_all _ fun z => (g.bound _ (r.packed_cells.packed w z)).1)
    (meter_space r g w).integrableOn

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
