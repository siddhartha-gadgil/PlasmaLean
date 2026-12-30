/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticMeasured
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitVisitors

/-! # Magnetic contact budget at a fixed physical strip scale -/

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

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}


/-- The inverse-power moments multiplying the scattering rate. -/
def diffusion {a : Preparation} {c : ℝ} (x : Zone a c 1) (k : Collar B)
    (i : Fin 4) (L₀ : ℝ) :=
  angular k 1 i L₀ * Occupation.amount x i 2 +
  variance k 1 i L₀ * Occupation.amount x i 1

/-- The geometry and velocity contribution, before division by physical length. -/
def drift {a : Preparation} {c : ℝ} (x : Zone a c 1) (k : Collar B)
    (i : Fin 4) (P V L₀ : ℝ) :=
  baseline k 1 i P V L₀ * Occupation.amount x i 0

theorem cost_scale (k : Collar B) (b : Family J x (Spatial.chargeUnit ε) M 10)
    (i : Fin 4) (P V L₀ t : ℝ) (q : 0 < ℓ) :
    burden b k ℓ i P V (L₀/ℓ) t =
      (entryDensity b i).toReal + t * diffusion x k i L₀ + drift x k i P V L₀ / ℓ := by
  have j : gain k ℓ i = gain k 1 i / ℓ := by
    unfold gain
    rw [mul_one,abs_mul,abs_of_pos q,div_div]
  have u : angular k ℓ i (L₀/ℓ) = angular k 1 i L₀ := by
    unfold angular
    rw [j]
    field_simp
  have v : variance k ℓ i (L₀/ℓ) = variance k 1 i L₀ := by
    unfold variance
    rw [j]
    field_simp
  have w : baseline k ℓ i P V (L₀/ℓ) = baseline k 1 i P V L₀ / ℓ := by
    unfold baseline geometric
    rw [mul_one,abs_mul,abs_of_pos q]
    field_simp
  unfold burden Occupation.cost diffusion drift
  rw [u,v,w]
  ring

theorem scale_window (q : 0 < ℓ) (p : 0 < L₀)
    (z : P / |Collar.coupling i| * k.A ≤ L₀) (c : 10*(L₀/ℓ) < k.δ) :
    Window k i ℓ P (L₀/ℓ) := by
  refine ⟨div_pos p q,?_,c⟩
  rw [abs_mul,abs_of_pos q,← div_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right z q.le

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
