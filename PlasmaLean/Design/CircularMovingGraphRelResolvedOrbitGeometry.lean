/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitSpan

/-! # Uniform magnetic estimates at a fixed reference surface -/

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

/-- A regular reference collar and its volume price. Both are
independent of the launch smoothing width and the physical scale. -/
structure Geometry (k : Collar B) (v : Device τ β) (ε : ℝ) (U : Set Space) : Prop where
  identifies : Identifies k v ε
  compact : IsCompact (closure k.Ω)
  inner : closure k.Ω ⊆ inside v
  marks : U ⊆ k.sheet
  thin : ∃ C > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) (1/2), volume.real (k.strip s) ≤ C*s

theorem Geometry.shield (a : Geometry k v ε U) :
    ∃ η > (0:ℝ), ∀ W ⊆ thickening η (faces v), ∀ w : ℝ, ∀ᶠ Λ in atTop,
      expand Λ k.Ω ⊆ shieldInner v W w Λ := by
  obtain ⟨e,p,n⟩ := LaunchStress.quiet_contains v a.compact a.inner
  refine ⟨e/2,half_pos p,?_⟩
  intro W s w
  filter_upwards [shield_contains p s w] with Λ i
  exact (preimage_mono (subset_closure.trans (n e ⟨p,le_rfl⟩))).trans i.2

variable {j : PulseSpecies} {s M₀ : ℝ}

/-- Only one traversal is charged even for repeated contacts. All times
are included. This is independent of the first-exit velocity envelope. -/
structure Access (k : Collar B) (U : Set Space) (ℓ : ℝ) (j : PulseSpecies)
    (s M₀ : ℝ) (R : Measure Book) : Prop where
  confined : ∀ᵐ z ∂R, k.Confined U ℓ s z
  initial : R (targets U ℓ 0) ≤ ENNReal.ofReal (ℓ^3 * (M₀ * s) * (10^20 * launchShare j))

theorem access (h : Measured r y K C) (g : Geometry k v ε U)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (law : Controlled D r.system (position j) R)
    (a : α (position j).castSucc.castSucc = 0)
    (m : Radius x (position j) P) (l : k.window (SI.light*Λ) (position j) P ≤ s)
    (sn : 0 ≤ s) (small : s < k.δ) (thin : volume.real (k.strip s) ≤ M₀*s) :
    Access k U (SI.light*Λ) j s M₀ R := by
  have q := confined h g.identifies o law a m l sn small g.marks
  refine ⟨q,(initial_bound h o obs law.toProcess q small).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have p := mul_pos light_pos d.length
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thin (pow_nonneg p.le 3))
  cases j <;> norm_num [launchShare]

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
