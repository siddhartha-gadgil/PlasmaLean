/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitRecorded

/-! # Uniformity of all scalar stocks and sources in the measured interior -/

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

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
include h

theorem steady_count (i : Fin 4) :
    Gross.Clock.Uniform (protectedSI v W w Λ) (r.system.u i).number := by
  intro t ht
  refine ⟨(Gross.phase x i t).real univ,?_⟩
  filter_upwards [ae_restrict_mem protectedSI_open.measurableSet] with z j
  rw [SI.phase_number,r.phase_quiet h ht j i]

theorem steady_kinetic (i : Fin 4) :
    Gross.Clock.Uniform (protectedSI v W w Λ) ((r.system.u i).moment (SI.kinetic i)) := by
  intro t ht
  refine ⟨∫ p, SI.kinetic i p ∂Gross.phase x i t,?_⟩
  filter_upwards [ae_restrict_mem protectedSI_open.measurableSet] with z j
  rw [← r.phase_quiet h ht j i,SI.phase_test,Capped.moment,PhaseMoment.mean]
  apply integral_congr_ae
  filter_upwards with p
  rw [Cuts.part,smul_eq_mul,mul_comm]

theorem steady_work (i : Fin 4) :
    Gross.Clock.Uniform (protectedSI v W w Λ) (r.system.work i) := by
  intro t ht
  refine ⟨0,?_⟩
  filter_upwards [ae_restrict_mem protectedSI_open.measurableSet] with z j
  rw [SI.System.work,(r.fixed_quiet h ht j).quiet,inner_zero_right,mul_zero]

theorem steady_law {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume.restrict (protectedSI v W w Λ),
      Operation.restore r.cells t z = (inventory x).cell t := by
  filter_upwards [ae_restrict_mem protectedSI_open.measurableSet] with z j
  change r.cells t (Spatial.back z) = _
  have i : Spatial.back z ∈ shieldInner v W w Λ := j
  rw [h.cells t ht i.2,unmixed,ite_eq_left (show Spatial.back z ∈ scaledInner v.v Λ from i.1)]

theorem steady_source (i : Fin 4) :
    Gross.Clock.Uniform (protectedSI v W w Λ) (r.system.source i) := by
  intro t ht
  refine ⟨10^20 * ∫ p, Rel.Transfer.rawLaw v.a.p b.P ((inventory x).cell t) (i.castSucc.castSucc,p),?_⟩
  filter_upwards [r.steady_law h ht] with z j
  rw [Operation.source r.thermal,j]

theorem steady_born (i : Fin 4) :
    Gross.Clock.Uniform (protectedSI v W w Λ) (r.system.born i) := by
  intro t ht
  refine ⟨10^20 * Fusion.keV * Operation.kinetic v.a.p b.P ((inventory x).cell t) i.castSucc.castSucc,?_⟩
  filter_upwards [r.steady_law h ht] with z j
  rw [Operation.born r.thermal,j]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
