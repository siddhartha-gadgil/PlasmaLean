/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2ProjectedSmall

/-! # Transfer the open bounds to the orthogonally projected traces -/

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

theorem project_near (i : CurvedFace) (l : ℝ) (pd : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (X Y : Space → Space),
      Move Ψ W ε → Traces i l Ψ ε X Y →
      TangentTraces i l Ψ δ (projected i Ψ X) (projected i Ψ Y) := by
  have dx : ContDiff ℝ 1 (l • (i.X ∘ i.toTestFace.map)) :=
    contDiff_const.smul i.ax.contDiff
  have dy : ContDiff ℝ 1 (l • (i.Y ∘ i.toTestFace.map)) :=
    contDiff_const.smul i.ay.contDiff
  have nx (q : Plane) : ⟪(l • (i.X ∘ i.toTestFace.map)) q,i.N q⟫ = 0 := by
    rw [Pi.smul_apply,Function.comp_apply,real_inner_smul_left,← i.components.1 q,i.normal,mul_zero]
  have ny (q : Plane) : ⟪(l • (i.Y ∘ i.toTestFace.map)) q,i.N q⟫ = 0 := by
    rw [Pi.smul_apply,Function.comp_apply,real_inner_smul_left,← i.components.2 q,i.normal,mul_zero]
  filter_upwards [distortion,small_projected i dx nx pd,small_projected i dy ny pd]
    with ε d a b Ψ W X Y m h
  have iv := (d Ψ W m).1
  exact ⟨⟨projected_smooth m.smooth iv h.cx,projected_smooth m.smooth iv h.cy,
    a Ψ W X m h.cx h.a,b Ψ W Y m h.cy h.b⟩,projected_tangent m.smooth iv,
    projected_tangent m.smooth iv⟩

theorem projected_control (pl : 0 < l) (pd : 0 < δ)
    (h : FaceBound i l m i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (X Y : Space → Space),
      Move Ψ W ε → Traces i l Ψ ε X Y →
      TraceControl i l m δ Ψ (projected i Ψ X) (projected i Ψ Y) := by
  obtain ⟨b,u,pb⟩ := ((traces_control pl pd h).and self_mem_nhdsWithin).exists
  filter_upwards [project_near i l pb,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pb)]
    with ε a pe Ψ W X Y d z
  have e : Move Ψ W b := ⟨d.smooth,d.fixed,fun x => (d.close x).trans pe,
    fun x => (d.second x).trans pe⟩
  exact u Ψ W _ _ e (a Ψ W X Y d z)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
