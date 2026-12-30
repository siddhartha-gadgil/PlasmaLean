/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossSphereMeasure

/-! # Exact geometric criterion for one-way thermal transport fractions -/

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

open IsotropicFlux

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem stock (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) (i : PulseSpecies) :
    Gross.population r.input.state.signals A i = volume.real A * (10^20 * launchShare i) := by
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have eq : r.input.state.signals.count i 0 =ᵐ[volume.restrict A]
      fun _ => 10^20*launchShare i := by
    filter_upwards [ae_restrict_mem ma] with p hp
    have f := r.fixed_quiet h z (j hp)
    change (r.system.u (position i)).number 0 p = _
    rw [f.number,SI.System.launch_number,mul_one]
  rw [Gross.population,Cuts.mass,integral_congr_ae eq,setIntegral_const,smul_eq_mul]

/-- Here the coordinates of the chart and of the enclosed measurable
region are in metres. Angles are counted with their chart multiplicity. -/
theorem area_to_volume (ma : MeasurableSet A) (p : 0 < volume.real A) (j : A ⊆ protectedSI v W w Λ)
    (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    {σ : ℝ} (s : |σ| = 1) {T : Set ℝ} (m : MeasurableSet T) (a : T ⊆ I) :
    let N := Gross.population r.input.state.signals A
    (∀ i, 0 < N i) ∧
    (∀ i, r.count X i σ T / N i =
      Gross.area X / volume.real A * (pulse x (position i) (fun _ => 1) T / (4*(10^20*launchShare i)))) ∧
    r.joulesAt X σ T / N .electron =
      Gross.area X / volume.real A * ((∑ i, pulse x i (SI.kinetic i) T) / (4*(10^20*launchShare .electron))) := by
  dsimp only
  refine ⟨fun i => ?_,?_⟩
  · rw [r.stock h ma j]
    exact Gross.initial_pos p i
  constructor
  · intro i
    rw [r.stock h ma j,r.count_area h f c s m a]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [r.stock h ma j,r.joules_area h f c s m a]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
