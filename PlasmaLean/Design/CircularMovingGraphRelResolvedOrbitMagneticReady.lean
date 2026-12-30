/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticSurface

/-! # Uniform choice of momentum and collar scales for a launch family -/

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


/-- Selected from the homogeneous run and its positive sources, independently
of physical scale, device realization and scattering parameters. -/
def radius (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) :=
  Classical.epsilon (Support b i)

theorem radius_spec (h : Measured r y K C) (i : Fin 4) :
    Support b i (radius b i) := Classical.epsilon_spec (support_exists h.preserved i)

/-- One admissible choice of the width in physical units. The preceding
relative estimate allows any positive width above the correction. -/
def span (k : Collar B) (i : Fin 4) (P : ℝ) :=
  max 1 (P / |Collar.coupling i| * k.A)

structure Ready (k : Collar B) (v : Device τ β) (ε : ℝ) (W U : Set Space)
    (M₀ w Λ : ℝ) {x : Zone v.a c 1} {u : Traces v} {J : Gaps u}
    (b : Family J x (Spatial.chargeUnit ε) M 10) : Prop where
  surface : Surface k v ε W U M₀
  safe : expand Λ k.Ω ⊆ shieldInner v W w Λ
  small : ∀ i, let P := radius b i;     Window k i (SI.light*Λ) P (span k i P/(SI.light*Λ)) ∧
      3 * (span k i P/(SI.light*Λ)) ≤ 1/2

theorem Surface.ready (s : Surface k v ε W U M₀) (w : ℝ)
    (b : Family J x (Spatial.chargeUnit ε) M 10) :
    ∀ᶠ Λ in atTop, Ready k v ε W U M₀ w Λ b := by
  have l : ∀ᶠ Λ in atTop, ∀ i, let P := radius b i;       Window k i (SI.light*Λ) P (span k i P/(SI.light*Λ)) ∧
        3 * (span k i P/(SI.light*Λ)) ≤ 1/2 :=
    eventually_all.mpr fun _ =>
      eventually_window (zero_lt_one.trans_le (le_max_left _ _)) (le_max_right _ _)
  filter_upwards [s.safe w,l] with Λ u t
  exact ⟨s,u,t⟩

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
