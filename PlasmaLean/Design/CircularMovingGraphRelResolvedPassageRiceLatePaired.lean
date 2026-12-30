/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateUniform

/-! # Uniform long-gap bounds at both prescribed tori -/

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

theorem paired_late (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), ∀ ε > (0:ℝ),
      ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
      ∀ b : Family J x (Spatial.chargeUnit ε) M 10, ∀ η > (0:ℝ),
      ∀ᶠ B : ℝ in atTop, ∀ w : ℝ, ∀ᶠ Λ in atTop, BothLate b W w Λ B η := by
  obtain ⟨δ,p,h⟩ := surfaces v
  refine ⟨δ,p,?_⟩
  intro W a ε e c M x u J b η j
  obtain ⟨k,m,M₁,M₂,f,g⟩ := h W a ε e
  have q := Wait.uniform (H:=PhaseData.core v.pair.R v.pair.z) b f (component_frontier
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.isClosed _) j
  have r := Wait.uniform (H:=PhaseData.core v.pair.S v.pair.w) b g (component_frontier
    v.pair.two.emb.periodicTorus.isCompact_range_torusMap.isClosed _) j
  filter_upwards [Real.tendsto_sqrt_atTop.eventually q,
      Real.tendsto_sqrt_atTop.eventually r,eventually_ge_atTop (0:ℝ)] with B l s p₀
  rw [Real.sq_sqrt p₀] at l s
  intro w
  filter_upwards [l w,s w] with Λ t v
  exact ⟨t,v⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
