/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Uniform

/-! # Small first jets after nonlinear composition -/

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


variable {T R : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {δ : ℝ}

/-- A smooth function vanishing on the zero section maps small C¹ inputs to
small C¹ outputs. Only local regularity near the zero section is used. -/
theorem small_compose (F : Plane × T → R) (s : ∀ q, ContDiffAt ℝ 1 F (q,0))
    (z : ∀ q, F (q,0) = 0) (p : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ η : Plane → T, ContDiff ℝ 1 η → Small ε η →
      Small δ (fun q => F (q,η q)) := by
  let L := Plane →L[ℝ] T
  let Y := Plane × T × L
  let a (y : Y) := (y.1,y.2.1)
  let b (y : Y) := (ContinuousLinearMap.id ℝ Plane).prod y.2.2
  have ca : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have cb : Continuous b :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp
      ((continuous_const (y := ContinuousLinearMap.id ℝ Plane)).prodMk continuous_snd.snd)
  let P (q : Plane) (u : T × L) := ContDiffAt ℝ 1 F (q,u.1) ∧ ‖F (q,u.1)‖ < δ ∧
    ‖(fderiv ℝ F (q,u.1)).comp (b (q,u))‖ < δ
  have near (q : Plane) (_hq : q ∈ angularCell) : ∀ᶠ y : Y in 𝓝 (q,0), P y.1 y.2 := by
    have e := ((s q).differentiableAt one_ne_zero).hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0:T) q))
    have ez : (fderiv ℝ F (q,0)).comp (b (q,0)) = 0 :=
      e.unique (show HasFDerivAt (fun t : Plane => F (t,0)) (0 : Plane →L[ℝ] R) q by
        simp_rw [z]
        exact hasFDerivAt_const _ _)
    have h : ‖F (a (q,0))‖ < δ := by simpa [a,z]
    have k : ‖(fderiv ℝ F (a (q,0))).comp (b (q,0))‖ < δ := by
      change ‖(fderiv ℝ F (q,0)).comp (b (q,0))‖ < δ
      simpa [ez]
    have t : Tendsto a (𝓝 (q,0)) (𝓝 (q,0)) := ca.tendsto _
    have d : ContinuousAt (fun y => fderiv ℝ F (a y)) (q,0) :=
      ((s q).continuousAt_fderiv one_ne_zero).tendsto.comp t
    exact (t.eventually ((s q).eventually (by norm_num))).and
      ((((s q).continuousAt.tendsto.comp t).norm.eventually (gt_mem_nhds h)).and
        ((d.clm_comp cb.continuousAt).norm.eventually (gt_mem_nhds k)))
  filter_upwards [compact_near (isCompact_Icc.prod isCompact_Icc) (p := P) near] with ε v η c h q hq
  have w : ‖(η q,fderiv ℝ η q)‖ < ε := by
    rw [Prod.norm_def]
    exact max_lt (h q hq).1 (h q hq).2
  obtain ⟨r,x,y⟩ := v q hq _ w
  refine ⟨x,?_⟩
  have e := ((r.differentiableAt one_ne_zero).hasFDerivAt.comp q
    ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk (c.differentiable one_ne_zero q).hasFDerivAt)).fderiv
  exact lt_of_eq_of_lt (congrArg norm e) y

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
