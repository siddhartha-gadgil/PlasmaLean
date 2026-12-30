/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossCosine

/-! # A quarter of the speed moment through every physical chart in each direction -/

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

open MaxwellGroup.Kirchhoff Real
namespace IsotropicFlux

variable {t : ℝ} {φ : Space → ℝ}

def pulse (x : Zone v.a c 1) (i : Fin 4) (φ : Space → ℝ) (T : Set ℝ) :=
  ∫ t in T, moment i φ (Gross.phase x i t)

/-- A single speed moment fixes the absolute flux through every chart,
with multiplicities counted in its geometric area. -/
theorem area (x : Zone v.a c 1) (i : Fin 4) (s : Continuous φ) (h : SymmetricWeight φ)
    (c : ContDiff ℝ 2 X) {T : Set ℝ} (m : MeasurableSet T) (a : T ⊆ I) :
    Gross.amount x X i φ T = Gross.area X * pulse x i φ T / 2 := by
  rw [Gross.surface _ _ _ _ c s m a,Gross.area,pulse,mul_div_assoc,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem m] with t ht
  exact mean_projection x (a ht) i s h _

theorem even (h : SymmetricWeight φ) (p : Space) : φ (-p) = φ p :=
  h (LinearIsometryEquiv.neg ℝ) p

end IsotropicFlux

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

/-- The radial SI phase gives the classical one-quarter coefficient
for either sign, even for a time-dependent reacting gas. -/
theorem transfer_area (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    {σ : ℝ} (s : |σ| = 1) {T : Set ℝ} (m : MeasurableSet T) (a : T ⊆ I)
    (i : Fin 4) {φ : Space → ℝ} (u : Continuous φ) (e : IsotropicFlux.SymmetricWeight φ) :
    r.transfer X i φ σ T = Gross.area X * IsotropicFlux.pulse x i φ T / 4 := by
  rw [r.transfer_half h f c s m a i u (IsotropicFlux.even e),
    IsotropicFlux.area x i u e c m a]
  ring

theorem count_area (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    {σ : ℝ} (s : |σ| = 1) {T : Set ℝ} (m : MeasurableSet T) (a : T ⊆ I) (i : PulseSpecies) :
    r.count X i σ T = Gross.area X * IsotropicFlux.pulse x (position i) (fun _ => 1) T / 4 :=
  r.transfer_area h f c s m a _ continuous_const (fun _ _ => rfl)

theorem joules_area (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    {σ : ℝ} (s : |σ| = 1) {T : Set ℝ} (m : MeasurableSet T) (a : T ⊆ I) :
    r.joulesAt X σ T = Gross.area X * (∑ i, IsotropicFlux.pulse x i (SI.kinetic i) T) / 4 := by
  rw [joulesAt,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ =>
    r.transfer_area h f c s m a i (SI.smooth i).continuous (IsotropicFlux.kinetic i)

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
