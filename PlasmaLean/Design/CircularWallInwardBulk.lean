/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDirectionShellEndpoints

/-! # Upper bound on energy in an inward tube -/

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

theorem CurvedFace.inward_bulk (i : CurvedFace) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < d →
      ∀ D ⊆ (fun p : BoxPoint => i.tube (-p.1,p.2)) '' cutBox h, ∀ P : Space → ℝ, Continuous P → (∀ x, 0 ≤ P x) →
        (∫ x in D, P x) ≤ C * ∫ p in cutBox h, P (i.tube (-p.1,p.2)) := by
  have e : i.flip.tube = fun p : BoxPoint => i.tube (-p.1,p.2) :=
    funext fun p => i.flip_tube p.1 p.2
  simpa only [e] using i.flip.tube_bulk

end Persist

end PlasmaLean.Circular.Construction.Flow
