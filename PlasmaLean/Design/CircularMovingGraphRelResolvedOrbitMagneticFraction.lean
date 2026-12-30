/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticScale

/-! # Contact fraction for all initial and newly created paths -/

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


/-- A contact from either side counts once, irrespective of duration or
recurrence. The numerator includes paths born after the launch. -/
def AllContacts (R : Measure Book) (U H : Set Space) (ℓ f : ℝ) : Prop :=
  R (reaching U ℓ) ≤ ENNReal.ofReal f *
    R (Crossing.residents (Gross.region H ℓ) 0)

def fractionBound (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (P V M₀ L₀ t ℓ : ℝ) :=
  3 * M₀ * L₀ / Gross.initial H j *
    (((entryDensity b (position j)).toReal + t * diffusion x k (position j) L₀) / ℓ +
      drift x k (position j) P V L₀ / ℓ^2)

theorem fraction_eq (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (P V M₀ L₀ t : ℝ) (l : 0 < ℓ) (vol : 0 < volume.real H) :
    ℓ^3 * (M₀ * (3*(L₀/ℓ))) * burden b k ℓ (position j) P V (L₀/ℓ) t =
      fractionBound b k j H P V M₀ L₀ t ℓ * (ℓ^3 * Gross.initial H j) := by
  have p := Gross.initial_pos vol j
  rw [cost_scale _ _ _ _ _ _ _ l,fractionBound]
  field_simp

theorem burden_nonneg (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (i : Fin 4) (l : 0 < ℓ) (p : 0 ≤ P) (v₀ : 0 ≤ V) (n : 0 < ρ) (q : 0 ≤ t) :
    0 ≤ burden b k ℓ i P V ρ t := by
  have d := geometric_nonneg k i l p v₀ n
  have e := gain_nonneg k ℓ i
  have a := Occupation.amount_nonneg x i 0
  have u := Occupation.amount_nonneg x i 1
  have r := Occupation.amount_nonneg x i 2
  unfold burden Occupation.cost baseline angular variance
  positivity

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
