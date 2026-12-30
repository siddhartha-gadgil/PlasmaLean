/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossDirection

/-! # One-way counts and joules measured on the actual SI momentum traces -/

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

namespace Measurement
variable (r : Measurement d)

/-- One orientation contributes only its positive crossing speeds.
The phase measure is evaluated at the physical point of the actual chart. -/
def transfer (X : Gross.Angle → Space) (i : Fin 4) (φ : Space → ℝ) (σ : ℝ) (T : Set ℝ) :=
  ∫ q in Gross.angles, ∫ t in T, oneWay i φ σ (Gross.normal X q)
    (SI.phase (r.system.u i) t (X q))

def count (X : Gross.Angle → Space) (i : PulseSpecies) (σ : ℝ) (T : Set ℝ) :=
  r.transfer X (position i) (fun _ => 1) σ T

def joulesAt (X : Gross.Angle → Space) (σ : ℝ) (T : Set ℝ) :=
  ∑ i : Fin 4, r.transfer X i (SI.kinetic i) σ T

variable (h : d.Preserved y r.cells) {σ : ℝ} {T : Set ℝ}
include h

theorem transfer_half (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (s : |σ| = 1) (m : MeasurableSet T) (a : T ⊆ I)
    (i : Fin 4) {φ : Space → ℝ} (w : Continuous φ) (even : ∀ p, φ (-p) = φ p) :
    r.transfer X i φ σ T = Gross.amount x X i φ T / 2 := by
  rw [transfer,Gross.surface _ _ _ _ c w m a,← integral_div]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem m] with t ht
  rw [r.phase_quiet h (a ht) (f (mem_range_self _))]
  exact oneWay_half (a ht) i w even s q

theorem count_half (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (s : |σ| = 1) (m : MeasurableSet T) (a : T ⊆ I) (i : PulseSpecies) :
    r.count X i σ T = Gross.amount x X (position i) (fun _ => 1) T / 2 :=
  r.transfer_half h f c s m a _ continuous_const (fun _ => rfl)

theorem joules_half (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (s : |σ| = 1) (m : MeasurableSet T) (a : T ⊆ I) :
    r.joulesAt X σ T = Gross.energy x X T / 2 := by
  rw [joulesAt,Gross.energy,Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => r.transfer_half h f c s m a i
    (SI.smooth i).continuous ?_)
  intro p
  simp [SI.kinetic,Capped.labWeight,Capped.shellEnergy]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
