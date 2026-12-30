/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationClosed

/-! # Harmonic components and their first jets up to a pressure sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

open GraphJet

def focus (B : Space → Space) (e : Space) := fun y => ⟪B y,e⟫

theorem focus_reg {n : ℕ∞ω} (c : ContDiff ℝ n X) (e : Space) :
    ContDiff ℝ n (focus X e) := c.inner ℝ contDiff_const

theorem focus_grad (c : ContDiff ℝ 1 X) (e x : Space) :
    gradient (focus X e) x = (fderiv ℝ X x).adjoint e := by
  apply ext_inner_right ℝ
  intro w
  unfold focus
  rw [inner_gradient_left,
    fderiv_inner_apply ℝ (c.differentiable one_ne_zero x) (differentiableAt_const e),
    ContinuousLinearMap.adjoint_inner_left]
  simp [real_inner_comm e]

theorem component_harmonic (c : ContDiff ℝ 2 X) (e : Space)
    (w : ∀ᶠ y in 𝓝 x, fieldCurl X y = 0 ∧ fieldDiv X y = 0) : lap (focus X e) x = 0 := by
  have k : gradient (focus X e) =ᶠ[𝓝 x] fun y => fderiv ℝ X y e := by
    filter_upwards [w] with y hy
    rw [focus_grad (c.of_le (by norm_num))]
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm,
      inner_apply_symm_of_curlOp_eq_zero hy.1]
  have a : ContDiff ℝ 1 (fderiv ℝ X) := c.fderiv_right (by norm_num)
  have d := a.differentiable one_ne_zero x
  have r : fderiv ℝ (gradient (focus X e)) x = fderiv ℝ (fderiv ℝ X) x e := by
    rw [k.fderiv_eq,fderiv_clm_apply d (differentiableAt_const e)]
    ext1 v
    simpa using (c.contDiffAt.isSymmSndFDerivAt (by norm_num) v e)
  have z : fieldDiv X =ᶠ[𝓝 x] fun _ => 0 := w.mono fun _ h => h.2
  have g := congrArg (fun L : Space →L[ℝ] ℝ => L e) z.fderiv_eq
  rw [trace_eq,fderiv_comp _ divergenceCLM.differentiableAt d,divergenceCLM.fderiv] at g
  rw [GraphJet.lap,trace_eq,Function.comp_apply,r]
  simpa using g

theorem Prepared.harmonic (h : Prepared D U B X) (o : IsOpen D)
    (e : Space) (x : Space) (q : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ D → lap (focus X e) y = 0 := by
  filter_upwards [(h.law x q).eventually_nhds] with y hy sy
  apply component_harmonic h.c
  filter_upwards [o.mem_nhds sy,hy] with z a b using ⟨b.1,b.2 a⟩

theorem lap_cont (c : ContDiff ℝ 2 u) : Continuous (lap u) := by
  have a : ContDiff ℝ 1 (gradient u) := grad_reg (c.of_le (by norm_num))
  rw [GraphJet.lap,trace_eq]
  exact divergenceCLM.continuous.comp (a.continuous_fderiv one_ne_zero)

theorem lap_zero (c : ContDiff ℝ 2 u) (g : x ∈ closure D)
    (h : ∀ᶠ y in 𝓝 x, y ∈ D → lap u y = 0) : lap u x = 0 := by
  have : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp g
  refine tendsto_nhds_unique_of_eventuallyEq
    ((lap_cont c).continuousAt.continuousWithinAt (s:=D)) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with y t z using z t

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
