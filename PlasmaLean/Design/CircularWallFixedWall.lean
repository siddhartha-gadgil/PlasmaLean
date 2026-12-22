/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwoCutPair

/-! # Transport and compactness of a shell with fixed outer wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData

theorem fixed_wall {R z : ℝ → ℝ → ℝ} (Φ : Space ≃ₜ Space) (axis : Φ (circle 0) = circle 0)
    (fixed : Φ '' range (torusMap R z) = range (torusMap R z)) (D : Set Space) :
    Φ '' (closure (core R z) \ D) = closure (core R z) \ Φ '' D := by
  rw [Set.image_sdiff Φ.injective, Φ.image_closure, shell_homeo Φ axis fixed]

theorem CurvedFace.compact_shell (i : CurvedFace) {R z : ℝ → ℝ → ℝ} {V : Set Space}
    (s : WallShell i.toClockFace V R z) : IsCompact (closure (core R z) \ core i.R i.z) :=
  s.compact.diff (i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)

end Persist

end PlasmaLean.Circular.Construction.Flow
