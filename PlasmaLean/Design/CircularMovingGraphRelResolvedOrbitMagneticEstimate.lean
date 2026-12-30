/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticReady

/-! # A simultaneous contact budget for the three thermal species -/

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


theorem AllContacts.mono {a b : ℝ} (p : AllContacts R U H ℓ a) (h : a ≤ b) :
    AllContacts R U H ℓ b :=
  p.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

def estimate (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (M₀ : ℝ) (α : Fin 6 → ℝ) (Λ : ℝ) :=
  let i := position j
  let P := radius b i
  fractionBound b k j H P SI.light M₀ (span k i P) (α i.castSucc.castSucc) (SI.light*Λ)

theorem Ready.bound (s : Ready k v ε W U M₀ w Λ b)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (a : 0 ≤ α (position j).castSucc.castSucc)
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ) :
    AllContacts R U H (SI.light*Λ) (estimate b k j H M₀ α Λ) := by
  obtain ⟨i,u⟩ := s.small (position j)
  exact relative h s.surface.geom s.surface.smooth s.safe obs g (radius_spec h _)
    light_pos.le (Speed.light _ _) i a
    (s.surface.thin _ ⟨mul_nonneg (by norm_num) i.1.le,u⟩) me vol sh

theorem eventually_thermal {p : ℝ → PulseSpecies → Prop}
    (a : ∀ j, ∀ᶠ Λ in atTop, p Λ j) : ∀ᶠ Λ in atTop, ∀ j, p Λ j := by
  filter_upwards [a .deuterium,a .tritium,a .electron] with Λ h g f j
  cases j
  · exact h
  · exact g
  · exact f

theorem estimate_small (b : Family J x (Spatial.chargeUnit ε) M 10)
    (k : Collar B) (H : Set Space) (M₀ : ℝ) (α : Fin 6 → ℝ) (q : 0 < t) :
    ∀ᶠ Λ in atTop, ∀ j, estimate b k j H M₀ α Λ ≤ t := by
  refine eventually_thermal (fun j => ?_)
  let i := position j
  let P := radius b i
  exact (fraction_fixed b k j H P SI.light M₀ (span k i P)
    (α i.castSucc.castSucc)).eventually (ge_mem_nhds q)

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
