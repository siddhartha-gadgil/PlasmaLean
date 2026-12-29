/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2FormBound

/-! # Neighbourhood bounds with no volume derivatives or curl conditions -/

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
    {A B K N : Map3} {δ ε l m n : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

/-- The input consists solely of the two one-sided surface traces, written
as restrictions of arbitrary ambient functions. -/
structure Traces (i : CurvedFace) (l : ℝ) (Ψ : Space ≃ₜ Space) (ε : ℝ)
    (X Y : Space → Space) : Prop where
  cx : ContDiff ℝ 1 (X ∘ movedPoint Ψ i)
  cy : ContDiff ℝ 1 (Y ∘ movedPoint Ψ i)
  a : Small ε (X ∘ movedPoint Ψ i - l • (i.X ∘ i.toTestFace.map))
  b : Small ε (Y ∘ movedPoint Ψ i - l • (i.Y ∘ i.toTestFace.map))

structure TangentTraces (i : CurvedFace) (l : ℝ) (Ψ : Space ≃ₜ Space) (ε : ℝ)
    (X Y : Space → Space) : Prop extends Traces i l Ψ ε X Y where
  tx : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = X (movedPoint Ψ i q)
  ty : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = Y (movedPoint Ψ i q)

abbrev traceCost (i : CurvedFace) (Ψ : Space ≃ₜ Space) (X Y : Space → Space) :=
  curvatureCost (movedPoint Ψ i) (movedNormal Ψ i)
    (X ∘ movedPoint Ψ i) (Y ∘ movedPoint Ψ i)

structure TraceControl (i : CurvedFace) (l m δ : ℝ) (Ψ : Space ≃ₜ Space)
    (X Y : Space → Space) : Prop where
  basis : Frame i (pullDensity i Ψ X) (pullDensity i Ψ Y)
  a : SmallTangential i (i.traceVector l i.X - pullDensity i Ψ X) δ
  b : SmallTangential i (i.traceVector l i.Y - pullDensity i Ψ Y) δ
  cont : Continuous (traceCost i Ψ X Y)
  bound : ∀ f : Label, Continuous f →
    -(m * weightedRow i f f) ≤ Load.potential (traceCost i Ψ X Y) f

theorem traces_control (pl : 0 < l) (pd : 0 < δ)
    (h : FaceBound i l m i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (X Y : Space → Space),
      Move Ψ W ε → TangentTraces i l Ψ ε X Y → TraceControl i l m δ Ψ X Y := by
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
  exact ⟨frame i m.smooth inv k.cx k.cy k.tx k.ty
      (ind Ψ X Y k.a k.b),
    r Ψ W X m k.cx k.a k.tx,
    s Ψ W Y m k.cy k.b k.ty,
    curvature_continuous sm cn imm k.cx k.cy,
    form_lower sm cn imm k.cx k.cy k.tx k.ty (perp i m.smooth inv) un pa pb
      (c Ψ W _ m k.cx k.a) (d Ψ W _ m k.cy k.b)⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
