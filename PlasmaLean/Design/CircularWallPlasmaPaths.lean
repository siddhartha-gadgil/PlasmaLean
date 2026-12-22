/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaLimit

/-! # Simultaneous frozen plasma limits on both equilibrium domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData Stress

def PlasmaPaths (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (P Q μ : ℝ) :=
  ∀ (Φ Ψ : ℝ → Space ≃ₜ Space), SmoothPath Φ → SmoothPath Ψ →
    ∀ γ : ℝ, 1 < γ → ∃ u v, PlasmaPath Φ F (core R z) γ P μ u ∧
      PlasmaPath Ψ G (core S w \ core R z) γ Q μ v

theorem CurvedStack.plasma_paths {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ P Q H x b : ℝ}
    (s : CurvedStack R z S w V (L • F) G L μ P Q H x b)
    (innerFrame : WallFrame (torusMap R z) (F ∘ torusMap R z) (G ∘ torusMap R z)) :
    PlasmaPaths R z S w (L • F) (L • G) P Q μ := by
  obtain ⟨ci,co⟩ := s.conserves innerFrame
  obtain ⟨δ,W,_,d,vf,vg,_⟩ := s
  intro Φ Ψ h k γ hg
  obtain ⟨u,hu⟩ := h.plasma_limit (coreSet_compact d)
    (fun _ m => Or.inl (subset_closure m)) d.oi.measurableSet vf (core_sub d) ci hg P μ
  obtain ⟨v,hv⟩ := k.plasma_limit (D := core S w \ core R z) (shellSet_compact d)
    (fun _ m => Or.inl (Or.inl ⟨subset_closure m.1,m.2⟩))
    (d.oo.measurableSet.diff d.oi.measurableSet) vg (shell_sub d) co hg Q μ
  exact ⟨u,v,hu,hv⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
