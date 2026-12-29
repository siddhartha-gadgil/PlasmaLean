/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Jump

/-! # Uniform estimates at a C²-near interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

/-- Data specified directly on a moved interface. Tangency and the
curl condition hold at every point, while closeness is measured in a
fundamental cell of the fixed labels. -/
structure NearbyFace (i : CurvedFace) (l : ℝ) (Ψ : Space ≃ₜ Space) (ε : ℝ)
    (X Y : Space → Space) : Prop where
  left : FaceField (movedPoint Ψ i) X
  right : FaceField (movedPoint Ψ i) Y
  a : Small ε (X ∘ movedPoint Ψ i - l • (i.X ∘ i.toTestFace.map))
  b : Small ε (Y ∘ movedPoint Ψ i - l • (i.Y ∘ i.toTestFace.map))

abbrev normalCost (i : CurvedFace) (Ψ : Space ≃ₜ Space) (X Y : Space → Space) :=
  normalJump (movedPoint Ψ i) (movedNormal Ψ i) X Y

abbrev pullDensity (i : CurvedFace) (Ψ : Space ≃ₜ Space) (X : Space → Space) :=
  piolaTrace Ψ i (X ∘ movedPoint Ψ i)

structure Controlled (i : CurvedFace) (l m δ : ℝ) (Ψ : Space ≃ₜ Space)
    (X Y : Space → Space) : Prop where
  basis : Frame i (pullDensity i Ψ X) (pullDensity i Ψ Y)
  a : SmallTangential i (i.traceVector l i.X - pullDensity i Ψ X) δ
  b : SmallTangential i (i.traceVector l i.Y - pullDensity i Ψ Y) δ
  cont : Continuous (normalCost i Ψ X Y)
  bound : ∀ f : Label, Continuous f →
    -(m * weightedRow i f f) ≤ Load.potential (normalCost i Ψ X Y) f

theorem control (pl : 0 < l) (pd : 0 < δ)
    (h : FaceBound i l m i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (X Y : Space → Space),
      Move Ψ W ε → NearbyFace i l Ψ ε X Y → Controlled i l m δ Ψ X Y := by
  obtain ⟨a,b,pa,pb,rfl,ha,hb⟩ := h
  have x : ContDiff ℝ 1 (i.X ∘ i.toTestFace.map) := i.ax.contDiff
  have y : ContDiff ℝ 1 (i.Y ∘ i.toTestFace.map) := i.ay.contDiff
  have t := trace_small i l x (fun q => ⟨_,i.components.1 q⟩) pd
  have u := trace_small i l y (fun q => ⟨_,i.components.2 q⟩) pd
  have dx : ContDiff ℝ 1 (l • (i.X ∘ i.toTestFace.map)) := contDiff_const.smul x
  have dy : ContDiff ℝ 1 (l • (i.Y ∘ i.toTestFace.map)) := contDiff_const.smul y
  filter_upwards [distortion,frame_open i pl,t,u,curvature_open dx ha,curvature_open dy hb]
    with ε iv ind r s c d Ψ W X Y m k
  have inv := (iv Ψ W m).1
  have imm := moved_imm i m.smooth inv
  have sm : ContDiff ℝ 2 (movedPoint Ψ i) := m.smooth.comp i.ak.contDiff
  obtain ⟨cn,un⟩ := normal i m.smooth inv
  exact ⟨frame i m.smooth inv k.left.smooth k.right.smooth k.left.tangent k.right.tangent
      (ind Ψ X Y k.a k.b),
    r Ψ W X m k.left.smooth k.a k.left.tangent,
    s Ψ W Y m k.right.smooth k.b k.right.tangent,
    jump_continuous k.left k.right sm imm cn.continuous,
    jump_bound k.left k.right sm imm cn.continuous un pa pb
      (c Ψ W _ m k.left.smooth k.a) (d Ψ W _ m k.right.smooth k.b)⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
