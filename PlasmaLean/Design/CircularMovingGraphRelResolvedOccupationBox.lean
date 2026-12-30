/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalLocalized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSample
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossPhase

/-! # Exact separation of the occupation measure on a protected physical set -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic
namespace Occupation
variable {D : Set Space} {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

def read (A : Set Space) (G : Space → ℝ≥0∞) (s : Gross.Tree.Kinetic.State) :=
  A.indicator (fun _ => G s.2.2) s.2.1

theorem read_meas (m : MeasurableSet A) (f : Measurable G) : Measurable (read A G) := by
  exact (f.comp measurable_snd.snd).indicator (m.preimage measurable_snd.fst)

def moment {k : Preparation} {c : ℝ} (x : Zone k c 1)
    (i : Fin 4) (G : Space → ℝ≥0∞) :=
  ∫⁻ t in I, ∫⁻ p, G p ∂Gross.phase x i t

variable (r : Measurement d) (h : d.Preserved y r.cells)
include h

theorem snapshot {t : ℝ} (ht : t ∈ I) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (D : Set Space) (i : Fin 4) (f : Measurable G) :
    (∫⁻ s, read A G s ∂Gross.Tree.Kinetic.sample D r.system i t) =
      volume (A ∩ D) * ∫⁻ p, G p ∂Gross.phase x i t := by
  rw [Crossing.snapshot _ _ _ _ (read_meas m f),mul_comm (volume (A ∩ D)),
    ← Measure.restrict_apply m,← lintegral_indicator_const m]
  apply lintegral_congr
  intro z
  by_cases j : z ∈ A
  · rw [r.phase_quiet h ht (q j) i]
    simp [read,j]
  simp [read,j]

/-- The role of the observation domain is exactly intersection with
the physical region. The time and momentum factor is independent of
the vessel and of its length scale. -/
theorem on_protected (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) (f : Measurable G) :
    (∫⁻ s, read A G s ∂occupied D r.system i 0 10) =
      volume (A ∩ D) * moment x i G := by
  have fin : volume (A ∩ D) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) reg.bd.measure_lt_top).ne
  rw [Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ (read_meas m f),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=10) (μ:=volume)),moment,
    ← lintegral_const_mul' _ _ fin]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact snapshot r h ht m q D i f

theorem bound (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) (f : Measurable G) :
    (∫⁻ s, read A G s ∂occupied D r.system i 0 10) ≤ volume A * moment x i G := by
  rw [on_protected r h reg m q i f]
  exact mul_le_mul_left (measure_mono inter_subset_left) _

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
