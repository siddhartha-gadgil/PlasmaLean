/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSurfaces
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideSigns

/-! # Both marked surfaces with buffered sign tests -/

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

namespace Magnetic.Passage

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}


open CoilControl.Newton Sheet

theorem core_signs {R Z : ℝ → ℝ → ℝ}
    (e : EmbeddedTorus R Z)
    (cp : IsCompact (closure (PhaseData.core R Z))) (ne : (PhaseData.core R Z).Nonempty)
    (g : Smooth k) (on : Set.range (Forms.torusMap R Z) ⊆ k.sheet)
    (P : Patch k (Set.range (Forms.torusMap R Z))) :
    ∃ p : Patch k (Set.range (Forms.torusMap R Z)), PairedSide p (PhaseData.core R Z) := by
  have cl := e.periodicTorus.isCompact_range_torusMap.isClosed
  have conn := isPreconnected_range e.periodicTorus.continuous_torusMap
  have op : IsOpen (PhaseData.core R Z) := cl.isOpen_compl.pathComponentIn _
  have off : ∀ x ∈ PhaseData.core R Z, x ∉ Set.range (Forms.torusMap R Z) :=
    fun _ hx => pathComponentIn_subset hx
  have fr : frontier (PhaseData.core R Z) ⊆ Set.range (Forms.torusMap R Z) := component_frontier cl _
  obtain ⟨one,both⟩ := Lorentz.both_sides conn op ne (by
    by_contra! empty
    exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) empty))
    off fr (fun x hx => by
      obtain ⟨g,m,h,_⟩ := e.flatten hx
      exact ⟨g,m,h⟩)
  have edge : frontier (PhaseData.core R Z) = Set.range (Forms.torusMap R Z) := Subset.antisymm fr fun _ i => ⟨one i,fun j => off _ (interior_subset j) i⟩
  apply P.signs g on op edge both
  intro x hx
  obtain ⟨f,i,j,_⟩ := e.flatten hx
  exact ⟨f,i,j⟩

theorem surfaces_side (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), ∀ ε > (0:ℝ),
      ∃ k m : Collar (supportField v ε), ∃ M₁ M₂ : ℝ,
        Surface k v ε W (firstMark v) M₁ ∧ Surface m v ε W (secondMark v) M₂ ∧
        (∃ r₀ : Patch k (firstMark v), PairedSide r₀ (PhaseData.core v.pair.R v.pair.z)) ∧
        (∃ r₀ : Patch m (secondMark v), PairedSide r₀ (PhaseData.core v.pair.S v.pair.w)) := by
  obtain ⟨δ,p,d⟩ := surfaces v
  refine ⟨δ,p,?_⟩
  intro W h ε o
  obtain ⟨k,m,M,N,K,T,⟨P⟩,⟨Q⟩⟩ := d W h ε o
  have a : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! u
    simp [u] at k
  obtain ⟨_,_,_,first,_⟩ := K.geom
  obtain ⟨_,_,_,last,_⟩ := T.geom
  exact ⟨k,m,M,N,K,T,
    core_signs v.pair.one.emb (a.subset v.pair.strict.subset).isCompact_closure n K.smooth first P,
    core_signs v.pair.two.emb a.isCompact_closure (n.mono v.pair.strict.subset) T.smooth last Q⟩

end Magnetic.Passage

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
