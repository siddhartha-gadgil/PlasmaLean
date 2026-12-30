/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitArrivals
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitVisitors

/-! # Entry and occupation per cubic metre of the protected kinetic plasma -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

def createdMomentum (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) (t : ℝ) : Measure Space :=
  volume.withDensity (fun p => ENNReal.ofReal (10^20 *
    Rel.Transfer.rawLaw v.a.p b.P ((inventory x).cell t) (i.castSucc.castSucc,p)))

theorem slice_eq (h : d.Preserved y r.cells) {t : ℝ} (ht : t ∈ I) (i : Fin 4) :
    ∀ᵐ z ∂volume.restrict (protectedSI v W w Λ),
      sourceSlice (r.system.u i) t z = createdMomentum b i t := by
  filter_upwards [r.steady_law h ht] with z g
  unfold sourceSlice PhaseMoment.cap createdMomentum
  rw [← withDensity_indicator measurableSet_ball]
  apply withDensity_congr_ae
  filter_upwards [r.thermal.source i t z] with p e
  rw [← g,Operation.restore,e]
  by_cases j : p ∈ ball (0:Space) (r.system.u i).R
  · rw [indicator_of_mem j,indicator_of_mem j]
  · rw [indicator_of_notMem j,indicator_of_notMem j,ENNReal.ofReal_zero]

def entryDensity (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) :=
  Gross.phase x i 0 univ + ∫⁻ t in Ioc (0:ℝ) 10, createdMomentum b i t univ

def dwellDensity {τ β c : ℝ} {v : Device τ β} (x : Zone v.a c 1) (i : Fin 4) :=
  ∫⁻ t in I, Gross.phase x i t univ

theorem instantaneous (h : d.Preserved y r.cells) {t : ℝ} (ht : t ∈ I) (i : Fin 4)
    (m : MeasurableSet H) (q : H ⊆ protectedSI v W w Λ) :
    (∫⁻ z in H, SI.phase (r.system.u i) t z univ) = volume H * Gross.phase x i t univ := by
  rw [mul_comm (volume H),← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem m] with z j
  rw [r.phase_quiet h ht (q j)]

theorem density_times (h : d.Preserved y r.cells) (i : Fin 4)
    (m : MeasurableSet H) (q : H ⊆ protectedSI v W w Λ) (u : volume H ≠ ⊤) :
    timeMass H r.system i = volume H * dwellDensity x i := by
  unfold timeMass dwellDensity
  rw [← lintegral_const_mul' _ _ u]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact instantaneous h ht i m q

theorem density_entries (h : d.Preserved y r.cells)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (m : MeasurableSet H) (q : H ⊆ protectedSI v W w Λ) (s : H ⊆ D) (u : volume H ≠ ⊤) :
    R (arriving H) = volume H * entryDensity b i := by
  rw [arrivals g m s,instantaneous h (by norm_num [I]) i m q,entryDensity,mul_add]
  congr 1
  unfold sourceMass
  rw [← lintegral_const_mul' _ _ u]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [mul_comm (volume H),← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono q le_rfl)
    (slice_eq h (Ioc_subset_Icc_self ht) i)] with z h
  rw [h]

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
