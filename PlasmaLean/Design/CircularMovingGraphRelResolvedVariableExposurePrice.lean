/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSpatial

/-! # Price the force mismatch in the full occupied measure -/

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

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

def exposurePrice (b : Family J x (Spatial.chargeUnit ε) M 10) (L V η ζ ξ H : ℝ) :=
  Real.sqrt (10 * speedFactor V * energyBudget η ζ ξ) *
    Real.sqrt ((10^20 * phaseCap b.P b.N L) * (H * powerCap (b.P.A+10*b.N) L 0))

theorem observed_exposure (h : ExactFields r K) (t : r.Bulk η ζ Θ)
    (obs : ObservationDomain v W w Λ A D) (v₀ : Speed i L V)
    (n : Window k i (SI.light*Λ) P ρ)
    (a : launchCost r k D ρ ξ)
    (area : volume.real (shell k (SI.light*Λ) ρ ∩ D) ≤ (SI.light*Λ)^2 * H) :
    Occupation.Variable.exposure B (SI.light*Λ) D r.system (shell k (SI.light*Λ) ρ) i ≤
      (SI.light*Λ)^2 * exposurePrice b L V η ζ ξ H := by
  have e : r.system.E 0 = 0 := by
    funext x
    exact (h.fixed 0 x (Or.inl rfl)).1
  have l := mul_pos light_pos d.length
  have f := exposure_budget obs.regular (shell_closed k (SI.light*Λ) ρ) l
    (inter_subset_right.trans (subset_closure.trans obs.sub)) r.system i (shell_field n)
    e t.electric t.magnetic a (ae_of_all _ (uniform_number r i))
    ((actual_cap r obs.regular i).mono fun _ m _ => v₀ _ m)

  have z := (zeroth_ceiling r obs.regular (shell_meas k (SI.light*Λ) ρ) i).trans
    (mul_le_mul_of_nonneg_right area (powerCap_nonneg _ _ _))
  rw [mul_assoc _ H] at z
  have q := (number_nonneg r.system i (0,0)).trans (uniform_number r i (0,0))
  refine f.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left z q)) (mul_nonneg l.le (Real.sqrt_nonneg _))).trans_eq ?_)
  rw [mul_left_comm (10^20 * phaseCap b.P b.N L) ((SI.light*Λ)^2),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq l.le]
  unfold exposurePrice
  ring

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
