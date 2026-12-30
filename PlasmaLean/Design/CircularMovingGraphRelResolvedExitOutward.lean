/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSpatial

/-! # A kinetic first-exit estimate in terms of the observed one-way flux -/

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

open Crossing
variable (h : d.Preserved y r.cells)
include h

/-- First exterior passage requires only continuous motion during the
lifetime. Particle additions and removals enter through the active
marginals. The interval may have either endpoint at a lifecycle event. -/
theorem outward_bound {T : Set ℝ} (m : MeasurableSet T) (u : T ⊆ I)
    (p : 0 < ρ) (q : closure (ball U ρ) ⊆ protectedSI v W w Λ)
    {i : Fin 4} {P : Measure Gross.Tree.Kinetic.Book}
    (g : Gross.Tree.Kinetic.Dynamics D r.system i P)
    {σ : ℝ} (s : |σ| = 1) :
    P (Crossing.exits U ρ T) ≤
      ENNReal.ofReal (r.transfer (Gross.sphereChart U ρ) i (fun _ => 1) σ T) := by
  have a := (Gross.sphere_range U p).trans (frontier_subset_closure.trans q)
  have c := (Gross.ball_chart U p le_rfl).smooth
  rw [r.transfer_area h a c s m u i continuous_const (fun _ _ => rfl),
    IsotropicFlux.sphere_area]
  let f := fun t => IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t)
  have j : IntegrableOn f T := (CrossingSize.moment_integrable x i).mono_set u
  have n : IntegrableOn (fun t => 4*Real.pi*ρ^2 * (f t/4)) T :=
    (j.div_const 4).const_mul _
  have e : (∫ t in T, 4*Real.pi*ρ^2 * (f t/4)) =
      4*Real.pi*ρ^2 * IsotropicFlux.pulse x i (fun _ => 1) T / 4 := by
    rw [integral_const_mul,integral_div,← mul_div_assoc]
    rfl
  rw [← e,ofReal_integral_eq_lintegral_ofReal n (ae_of_all _ fun t => by
    have z : 0 ≤ f t := moment_nn _ _
    change 0 ≤ 4*Real.pi*ρ^2 * (f t/4)
    positivity)]
  apply exit_bound g m u
  intro l
  exact setLIntegral_mono' m (fun _ ht =>
    r.instantaneous_bound h (u ht) p (subset_closure.trans q) D i l)

theorem exits_le_count {T : Set ℝ} (m : MeasurableSet T) (u : T ⊆ I)
    (p : 0 < ρ) (q : closure (ball U ρ) ⊆ protectedSI v W w Λ)
    (j : PulseSpecies) {P : Measure Gross.Tree.Kinetic.Book}
    (g : Gross.Tree.Kinetic.Dynamics D r.system (position j) P)
    {σ : ℝ} (s : |σ| = 1) :
    P (Crossing.exits U ρ T) ≤ ENNReal.ofReal (r.count (Gross.sphereChart U ρ) j σ T) :=
  r.outward_bound h m u p q g s

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
