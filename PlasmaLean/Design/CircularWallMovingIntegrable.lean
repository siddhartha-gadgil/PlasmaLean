/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFaceSweep

/-! # Integrability of continuous tests on nearby moved regions -/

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

theorem moving_integrable {Φ : ℝ → Space ≃ₜ Space} {D U : Set Space} {P : Space → ℝ}
    (h : SmoothPath Φ) (cp : IsCompact (closure D)) (op : IsOpen U)
    (sub : closure D ⊆ U) (c : ContinuousOn P U) :
    IntegrableOn P D ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ), IntegrableOn P (Φ s '' D) := by
  refine ⟨((c.mono sub).integrableOn_compact cp).mono_set subset_closure,?_⟩
  have near := uniform_on_shell cp (op.preimage h.forward.continuous)
    (fun x hx => by simpa [h.start] using sub hx)
  filter_upwards [near] with s hs
  have inc : Φ s '' closure D ⊆ U := image_subset_iff.mpr hs
  exact ((c.mono inc).integrableOn_compact (cp.image (Φ s).continuous)).mono_set
    (image_mono subset_closure)

end Persist

end PlasmaLean.Circular.Construction.Flow
