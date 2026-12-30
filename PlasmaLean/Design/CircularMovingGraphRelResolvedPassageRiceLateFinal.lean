/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateBoth

/-! # Passage-weighted return times at high angular rates -/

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

/-- Passage-weighted tightness and separation from zero of the angular
coefficient times the delay until the next crossing. A single choice of
interval works at both tori, for both directions and all four thermal
species, independently of the layer width, device length and rate vector.
Nonreturns are charged against the error budget. -/
theorem paired_interval (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10, ∀ η > (0:ℝ),
    ∃ a > (0:ℝ), ∃ B > a, 1 ≤ B ∧
      ∀ w : ℝ, ∀ᶠ Λ in atTop, FractionAt b W w Λ a B η := by
  obtain ⟨d,p,f⟩ := paired_quick v
  obtain ⟨d',p',f'⟩ := paired_late v
  refine ⟨min d d',lt_min p p',?_⟩
  intro W h ε e c M x u J b η g
  have i := small_price x v.pair.one.emb g
  have j := small_price x v.pair.two.emb g
  obtain ⟨ε₀,s,t,k⟩ := (eventually_mem_nhdsWithin.and (i.and j)).exists
  obtain ⟨a,q,h₀⟩ := f W (h.trans (thickening_mono (min_le_left _ _) _)) ε e b ε₀ s
  have w₀ := f' W (h.trans (thickening_mono (min_le_right _ _) _)) ε e b ε₀ s
  obtain ⟨B,z,v,r⟩ := (w₀.and ((eventually_gt_atTop a).and (eventually_ge_atTop 1))).exists
  refine ⟨a,q,B,v,r,?_⟩
  intro w
  filter_upwards [h₀ w,z w] with Λ l m
  exact actual l m q v r t k

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
