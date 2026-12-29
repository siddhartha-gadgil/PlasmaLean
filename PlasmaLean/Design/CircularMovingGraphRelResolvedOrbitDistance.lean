/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitOffset

/-! # Normalized direct-contact laws and physical gyro distances on both marks -/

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

variable {m : Collar B} {j : PulseSpecies} {ℓ H M₁ M₂ : ℝ}

/-- At every instant preceding contact, the measured particle
position is within L metres of the physical sheet. -/
def Near (U : Set Space) (ℓ L : ℝ) (z : Book) : Prop :=
  ∀ t ∈ Icc (z first).1 (z last).1, trace ℓ z t ∈ U →
    ∀ s ∈ Icc (z first).1 t, ∃ y ∈ Gross.region U ℓ, dist (particlePosition z s) y ≤ L

theorem Tracks.near (g : Tracks k U) (p : 0 < ℓ) {z : Book}
    (a : k.Confined U ℓ (L/ℓ) z) : Near U ℓ L z := by
  intro t j o s i
  obtain ⟨b,c⟩ := a t j o i
  obtain ⟨y,m,h⟩ := g _ b
  refine ⟨ℓ • y,⟨y,m,rfl⟩,?_⟩
  have q := (le_div_iff₀ p).mp (h.trans c)
  rw [mul_comm] at q
  have u : dist (ℓ • trace ℓ z s) (ℓ • y) ≤ L := by
    rw [dist_smul₀,Real.norm_of_nonneg p.le]
    exact q
  rwa [trace,smul_inv_smul₀ p.ne'] at u

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
