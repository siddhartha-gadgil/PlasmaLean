/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMomentCost

/-! # Existence and continuity of the shell energy projection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology

open scoped ComplexConjugate

open MeasureTheory


theorem projection_exists {D : Set Space} (cp : IsCompact D) (b : ShellL2 D) :
    ∃ v, ShellProjection D b v := by
  let S : Set (ShellL2 D) := {w | ∃ F, ∃ h : ClosedTest D F, (h.mem cp).toLp F = w}
  obtain ⟨v,pair,orth,_⟩ := hilbert_min S b
  refine ⟨v,(null_iff cp _ _).mpr ?_,?_⟩
  · intro F hf
    rw [← shell_inner _ (hf.mem cp),← shell_inner b (hf.mem cp)]
    exact pair _ ⟨F,hf,rfl⟩
  · intro z hz
    apply orth
    rintro _ ⟨F,hf,rfl⟩
    rw [shell_inner,hz F hf]

theorem projected_limit {D : Set Space} (cp : IsCompact D) (b v : ℝ → ShellL2 D)
    (b₀ v₀ : ShellL2 D) (p : ∀ᶠ s in 𝓝[≠] (0:ℝ), ShellProjection D (b s) (v s))
    (p₀ : ShellProjection D b₀ v₀) (lim : Tendsto b (𝓝[≠] 0) (𝓝 b₀)) :
    Tendsto (fun s => ‖v s‖^2) (𝓝[≠] 0) (𝓝 (‖v₀‖^2)) := by
  have tv : Tendsto v (𝓝[≠] 0) (𝓝 v₀) := by
    refine Metric.tendsto_nhds.mpr fun ε pe => ?_
    filter_upwards [p,Metric.tendsto_nhds.mp lim ε pe] with s ps hs
    rw [dist_eq_norm] at hs ⊢
    exact (ps.sub cp p₀).le.trans_lt hs
  exact tv.norm.pow 2

end PlasmaLean.Circular.Construction.Flow.Persist
