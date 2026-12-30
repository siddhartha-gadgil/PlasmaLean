/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowPath
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowTime

/-! # A signed flow identity on every measurable interval -/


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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}

theorem balance (r₀ : Patch k U) (ck : Smooth k) (r : Measurement d)
    (h : d.Preserved y r.cells) (obs : ObservationDomain v W w Λ A D)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) (i : Fin 4)
    (a : Scale t Δ) (s : Stairs ψ κ N) (m : ℕ) {T : Set ℝ} (j : MeasurableSet T) :
    IntegrableOn (displayed r₀ i (SI.light*Λ) t Δ (ψ m)) (slab T) (occupied D r.system i 0 10) ∧
      (∫ z in slab T, sensed r₀ r.system i (SI.light*Λ) t Δ (ψ m) z ∂occupied D r.system i 0 10) =
        ∫ z in slab T, displayed r₀ i (SI.light*Λ) t Δ (ψ m) z ∂occupied D r.system i 0 10 := by
  refine even_time r h obs.regular i _ _ (sensed_int obs.regular _ _ (s.regular m)
    (s.covers m) ck r₀ _ a) (reflected _ _ (s.regular m) ck r₀
      (mul_pos light_pos d.length) a ?_) j
  exact fun _ j => inside_zone o
    (k.strip_subset (half_lt_self k.positive) (r₀.support j))

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
