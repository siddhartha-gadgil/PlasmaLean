/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptLinearize
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundScaled

/-! # The jump area and transverse traces under spatial dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open RelBackground
variable {L : ℝ} {b : Face} {B : Space → Space}

/-- Length dilation at unchanged magnetic amplitude. -/
def Face.scale (b : Face) (L : ℝ) : Face where
  F := L • b.F
  n := b.n
  J := b.J
  c := contDiff_const.smul b.c
  cn := b.cn
  cj := b.cj
  unit := b.unit

theorem Face.area_scale (b : Face) (L : ℝ) :
    (b.scale L).area = L^2 * b.area := by
  simp only [scale,area,faceJac_dilate,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem Trace.scale {x v y : Space} (p : 0 < L)
    (d : Trace B x (L⁻¹ • v) y) :
    Trace (B ∘ Dilation.back L) (L • x) v y := by
  have b : Tendsto (fun z : ℝ × Space => z.2) (cone v) (𝓝 v) := tendsto_snd
  have e : Tendsto (fun z : ℝ × Space => z.1) (cone v) (𝓝[>] 0) := tendsto_fst
  have a := d.comp (e.prodMk (b.const_smul (L⁻¹)))
  refine a.congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply,Dilation.back,smul_add,inv_smul_smul₀ p.ne',
    smul_comm (L⁻¹) z.1]

theorem Follows.scale (d : Follows B b) (p : 0 < L) :
    Follows (B ∘ Dilation.back L) (b.scale L) := by
  intro q v h
  have a : 0 < ⟪b.n q,L⁻¹ • v⟫ := by
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr p) h
  obtain ⟨X,Y,g,j,r⟩ := d q _ a
  refine ⟨X,Y,g.scale p,?_,r⟩
  rw [← smul_neg] at j
  exact j.scale p

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
