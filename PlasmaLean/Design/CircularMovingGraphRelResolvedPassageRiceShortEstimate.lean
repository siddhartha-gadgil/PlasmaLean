/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortAssemble

/-! # Flux of slow crossings and occupation cost of the others -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

open Detector

def Screen.charge (o : Screen j ξ i δ) (Y : SI.System W) (D : Set Space)
    (ℓ Δ : ℝ) (y : Space) :=
  ∫ s, Detector.cost (wide (Gross.region A ℓ) Δ) (sensor Y i o.pos y).2.1 s
    ∂Kinetic.occupied D Y i 0 10

/-- The short-delay bound for a single regular surface. No field or rate
bounds are needed at this stage. -/
theorem Screen.estimate (o : Screen j ξ i δ) (p : 0 < ℓ) (q : 0 < Δ)
    (l : 0 < δ) (s : |σ| = 1) (e : SI.light * Δ ≤ ℓ * o.r)
    (d : Cuts.Regular D) (f : Process D Y i P)
    (h : ∀ᵐ z ∂P, Good (Gross.region A ℓ) i z)
    (a : ∀ g, Continuous g → Reads (j.scale p) ξ i σ P g)
    (b : Formula (j.scale p) ξ i (-σ) P) :
    ∃ H : Kinetic.Book → ℝ, Integrable H P ∧
      (∀ᵐ z ∂P, ((quick (Gross.region A ℓ) σ Δ z).card : ℝ) ≤ H z) ∧
      (∫ z, H z ∂P) ≤ δ * (ℓ^2 * mass X ξ i) + ∑ y ∈ o.points, o.charge Y D ℓ Δ y := by
  have u : Formula (j.scale p) ξ i σ P := fun _ m => Tallies.borel a m
  obtain ⟨m,r⟩ := slow_budget a l
  rw [mass_scale] at r
  have t (y : Space) := seen_budget d f q (sensor_mem Y i o.pos y)
    (sensor_admissible D Y i o.pos y) h σ
  simp_rw [sensor_value] at t
  choose H k g z using t
  refine ⟨fun x => ((small (j.scale p) ξ i σ δ x).card : ℝ) + ∑ y ∈ o.points, H y x,
    m.add (integrable_finsetSum _ fun y _ => k y),?_,?_⟩
  · have w : ∀ᵐ x ∂P, ∀ y ∈ o.points,
        ((seen (Gross.region A ℓ) σ Δ (shutter o.pos y) x).card : ℝ) ≤ H y x :=
      (o.points.eventually_all).mpr fun y _ => g y
    filter_upwards [w,h,causal f,u.positioned,b.positioned] with x j k m n y
    exact (o.cover p s k m n y e).trans (add_le_add le_rfl (Finset.sum_le_sum j))
  rw [integral_add m (integrable_finsetSum _ fun y _ => k y),
    integral_finsetSum _ fun y _ => k y]
  exact add_le_add r (Finset.sum_le_sum fun y _ => z y)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
