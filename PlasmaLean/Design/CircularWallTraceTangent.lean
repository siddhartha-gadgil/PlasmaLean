/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClearance

/-! # Tangency of winding traces and field tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

theorem CurvedFace.trace_tangent (i : CurvedFace) {G W : Space → Space} {t x r b : ℝ}
    (a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b)
    (tr : ∀ y, W (i.toTestFace.map y) = a.X y) (L : ℝ) :
    TangentTrace i.R i.z (L • W) := by
  intro q
  obtain ⟨u,w,_,e,_⟩ := a.flow q
  refine ⟨L • (u,w), ?_⟩
  change fderiv ℝ i.toTestFace.map q (L • (u,w)) = L • W (i.toTestFace.map q)
  rw [map_smul,e,tr]

theorem field_tangent {R z : ℝ → ℝ → ℝ} {Y : Space → Space} {α : ℝ}
    (tor : FieldTorus Y R z α) (emb : EmbeddedTorus R z) : TangentTrace R z Y :=
  field_line_tangent tor emb

end Persist

end PlasmaLean.Circular.Construction.Flow
