/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFixedWall

/-! # Preservation of the shell when its outer core is fixed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open PhaseData

theorem fixed_wall_of_core {R z : ℝ → ℝ → ℝ} (Φ : Space ≃ₜ Space)
    (same : Φ '' core R z = core R z) (D : Set Space) :
    Φ '' (closure (core R z) \ D) = closure (core R z) \ Φ '' D := by
  rw [Set.image_sdiff Φ.injective, Φ.image_closure, same]

end Persist

end PlasmaLean.Circular.Construction.Flow
