/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAutomaticGraph

/-! # Compatibility of normal graph rates under matching interface motions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric CircleEquation

open scoped ComplexConjugate

open MeasureTheory


open PhaseData

namespace CurvedFace

theorem match_rate (i : CurvedFace) {Φ Ψ : ℝ → Space ≃ₜ Space}
    (boundary : ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' range i.toTestFace.map = Ψ s '' range i.toTestFace.map)
    (a : SmoothPath Φ) (b : SmoothPath Ψ) :
    graphRate (i.closestHeight Φ) = graphRate (i.closestHeight Ψ) := by
  funext q
  have same : i.closestHeight Φ q =ᶠ[𝓝 0] i.closestHeight Ψ q := by
    filter_upwards [eventually_nhdsWithin_iff.mp boundary] with s hs
    by_cases z : s = 0
    · subst s
      rw [(i.closest_local a q).2.1,(i.closest_local b q).2.1]
    · unfold closestHeight
      rw [hs z]
  exact same.deriv_eq

theorem closest_graph (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space}
    (a : SmoothPath Φ) (axis : circle 0 ∈ core i.R i.z) :
    ∃ h : Plane → ℝ → ℝ, GraphHeight i h ∧ graphRate h = graphRate (i.closestHeight Φ) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' core i.R i.z = i.graphCore (fun q => h q s) := by
  obtain ⟨h,ch,eq⟩ := i.smooth_graph a
  refine ⟨h,ch,?_,i.graph_core_motion a axis (v := fun s q => h q s) eq⟩
  obtain ⟨d,pd,root⟩ := i.uniform_root a
  have small := i.graph_small ch.smooth ch.start ch.per pd
  funext q
  have same : h q =ᶠ[𝓝 0] i.closestHeight Φ q := by
    filter_upwards [root,eventually_nhdsWithin_iff.mp (eq.and small)] with s rs hs
    by_cases z : s = 0
    · subst s
      rw [ch.start,(i.closest_local a q).2.1]
    · apply (rs q _ ((hs z).2 q)).mp
      rw [(hs z).1]
      exact ⟨q,rfl⟩
  exact same.deriv_eq

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
