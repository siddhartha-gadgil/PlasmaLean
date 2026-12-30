/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceJump

/-! # Surface formula for the gradient of the volume fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}


theorem weighed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space → E} [IsFiniteMeasure μ] (h : 0 < r) (c : Continuous F) (x : Space) :
    Integrable (fun y => density r (x-y) • F y) μ :=
  (((smooth r).continuous.comp (continuous_const.sub continuous_id)).smul c
    ).integrable_of_hasCompactSupport
      ((compact h).comp_homeomorph (Homeomorph.subLeft x)).smul_right

theorem gradient_fraction (l : Level b d) (h : 0 < r) (x : Space) :
    gradient (fraction r O) x = sheetCurrent r (areaMeasure b) (gradient d) x := by
  let _ : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr b.regular.bd.measure_lt_top.ne
  have c : ContDiff ℝ 1 (fun y => density r (x-y)) :=
    ((smooth r).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have f (y : Space) (v : Space) :
      fderiv ℝ (fun z => density r (x-z)) y v = -fderiv ℝ (density r) (x-y) v := by
    have a := ((smooth r).differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜:=ℝ) y).const_sub x)
    change fderiv ℝ ((density r) ∘ HSub.hSub x) y v = _
    rw [a.fderiv]
    simp
  apply ext_inner_left ℝ
  intro v
  have a := l.gauss c v
  simp only [f,integral_neg,neg_inj] at a
  rw [real_inner_comm,inner_gradient_left,sheetCurrent,← integral_inner
    (weighed h l.normal_continuous x)]
  unfold fraction mass
  rw [(derivative_average (smooth r) (compact h) x).fderiv,ContinuousLinearMap.integral_apply
    (integrable_shift (contDiff_infty_iff_fderiv.mp (smooth r)).2.continuous
      ((compact h).fderiv ℝ) x),a]
  apply integral_congr_ae
  filter_upwards with y
  rw [real_inner_smul_right,real_inner_comm,mul_comm]

def term (O : Set Space) (p r : ℝ) (g : Space → ℝ) (x : Space) :=
  p * fraction r O x + transition r O g x / 2

theorem term_smooth (b : Surface O) (h : 0 < r) (e : Squared g) :
    ContDiff ℝ ∞ (term O p r g) := by
  obtain ⟨K,_,v⟩ := e.uniform
  exact (contDiff_const.mul (smooth_fraction b.regular.bd h)).add
    ((smooth_transition (v K le_rfl) b.regular.bd h).div_const _)

theorem term_gradient (l : Level b d) (h : 0 < r) (e : Squared g) (x : Space) :
    gradient (term O p r g) x =
      (p+(1/2-fraction r O x)*scalar r g x) •
        sheetCurrent r (areaMeasure b) (gradient d) x +
      (fraction r O x*(1-fraction r O x)/2) • gradient (scalar r g) x := by
  obtain ⟨K,_,v⟩ := e.uniform
  have a := (smooth_fraction b.regular.bd h).differentiable (by simp) x
  have j := ((v K le_rfl).smooth h).differentiable (by simp) x
  rw [← gradient_fraction l h]
  apply ext_inner_right ℝ
  intro z
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left,inner_gradient_left,inner_gradient_left]
  have q := a.hasFDerivAt
  have k := (q.const_mul p).add (((q.mul (q.const_sub 1)).mul j.hasFDerivAt).mul_const (2:ℝ)⁻¹)
  unfold term transition
  simp only [div_eq_mul_inv]
  erw [k.fderiv]
  simp
  ring

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
