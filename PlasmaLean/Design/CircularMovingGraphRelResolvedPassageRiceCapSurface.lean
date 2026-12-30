/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapMeasured

/-! # Matching the prescribed geometric mark to the measured boundary -/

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

theorem edge_eq (e : EmbeddedTorus R Z)
    (cp : IsCompact (closure (PhaseData.core R Z))) (ne : (PhaseData.core R Z).Nonempty) :
    frontier (PhaseData.core R Z) = Set.range (Forms.torusMap R Z) := by
  have cl := e.periodicTorus.isCompact_range_torusMap.isClosed
  have conn := isPreconnected_range e.periodicTorus.continuous_torusMap
  have op : IsOpen (PhaseData.core R Z) := cl.isOpen_compl.pathComponentIn _
  have off : ∀ x ∈ PhaseData.core R Z, x ∉ Set.range (Forms.torusMap R Z) :=
    fun _ hx => pathComponentIn_subset hx
  have fr : frontier (PhaseData.core R Z) ⊆ Set.range (Forms.torusMap R Z) := component_frontier cl _
  obtain ⟨one,_⟩ := Lorentz.both_sides conn op ne (by
    by_contra! empty
    exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) empty))
    off fr (fun x hx => by
      obtain ⟨g,m,h,_⟩ := e.flatten hx
      exact ⟨g,m,h⟩)
  exact Subset.antisymm fr fun _ i => ⟨one i,fun j => off _ (interior_subset j) i⟩

def Edge (A U : Set Space) (ℓ : ℝ) : Prop := ∀ x : Space, x ∈ frontier A ↔ ℓ⁻¹ • x ∈ U

theorem mark_edge (e : EmbeddedTorus R Z)
    (cp : IsCompact (closure (PhaseData.core R Z))) (ne : (PhaseData.core R Z).Nonempty)
    (p : 0 < ℓ) :
    Edge (Gross.region (PhaseData.core R Z) ℓ) (Set.range (Forms.torusMap R Z)) ℓ := by
  intro x
  let m : Space ≃ₜ Space := Homeomorph.smulOfNeZero ℓ p.ne'
  change x ∈ frontier (m '' PhaseData.core R Z) ↔ _
  rw [← m.image_frontier,edge_eq e cp ne,m.image_eq_preimage_symm]
  exact Iff.rfl

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
