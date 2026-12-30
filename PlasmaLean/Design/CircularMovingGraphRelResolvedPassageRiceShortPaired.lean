/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortMark

/-! # Uniform short inter-passage estimates on both marked tori -/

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
variable {B : Space → Space} {κ : Collar B} {U : Set Space} {N C H K : ℝ}

/-- One positive short-delay threshold for both marks, all four species
and either orientation. Every return within this threshold divided by
the angular coefficient is counted. This is a bound on passages,
including repetitions, with no restriction to particles present at launch. -/
theorem paired_quick (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∀ η > (0:ℝ), ∃ a > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, BothQuick b W w Λ a η := by
  obtain ⟨δ,p,q⟩ := Passage.surfaces v
  refine ⟨δ,p,?_⟩
  intro W h ε e c M x u J b η g
  obtain ⟨k,k',_,_,s,s',_,_⟩ := q W h ε e
  have w : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! h
    simp [h] at k
  have w' := (w.subset v.pair.strict.subset).isCompact_closure
  have n' := n.mono v.pair.strict.subset
  obtain ⟨j⟩ := chart_torus v.pair.one.emb v.pair.one.analytic v.pair.one.irr n w'
  obtain ⟨j'⟩ := chart_torus v.pair.two.emb v.pair.two.analytic v.pair.two.irr n' w.isCompact_closure
  obtain ⟨a,f,l⟩ := mark_quick j (turns_torus v.pair.one.emb w' n)
    (surface_edge v.pair.one.emb) (closure_mono v.pair.strict.subset) s b g
  obtain ⟨a',f',l'⟩ := mark_quick j' (turns_torus v.pair.two.emb w.isCompact_closure n')
    (surface_edge v.pair.two.emb) Subset.rfl s' b g
  refine ⟨min a a',lt_min f f',?_⟩
  intro w
  filter_upwards [l w,l' w] with Λ z z'
  exact ⟨z.reduce (min_le_left _ _),z'.reduce (min_le_right _ _)⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
