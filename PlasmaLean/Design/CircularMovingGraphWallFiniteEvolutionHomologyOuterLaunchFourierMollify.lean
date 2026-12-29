/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierTruncate

/-! # Periodic mollification with uniform control of the angular differential -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




namespace FourierTest

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local instance : (volume : Measure Plane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

def mollify (b : ContDiffBump (0 : Plane)) (h : Plane → X) : Plane → X :=
  convolution (b.normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem mollify_smooth (b : ContDiffBump (0 : Plane)) {h : Plane → ℝ} (c : Continuous h) :
    ContDiff ℝ ∞ (mollify b h) :=
  HasCompactSupport.contDiff_convolution_left _ b.hasCompactSupport_normed b.contDiff_normed
    c.locallyIntegrable

theorem mollify_period (b : ContDiffBump (0 : Plane)) {h : Plane → ℝ} (p : Periodic h) :
    Periodic (mollify b h) := by
  have s (a : Plane) (e : ∀ z, h (z+a) = h z) (z : Plane) :
      mollify b h (z+a) = mollify b h z := by
    unfold mollify convolution
    apply integral_congr_ae
    filter_upwards with y
    rw [show z+a-y = z-y+a by abel,e]
  exact ⟨fun x y => by simpa using s (2*π,0) (by rintro ⟨u,v⟩; simp [p.first]) (x,y),
    fun x y => by simpa using s (0,2*π) (by rintro ⟨u,v⟩; simp [p.second]) (x,y)⟩

theorem mollify_deriv (b : ContDiffBump (0 : Plane)) {h : Plane → ℝ}
    (c : ContDiff ℝ 2 h) {C : ℝ} (d : ∀ z, ‖fderiv ℝ h z‖ ≤ C) (z : Plane) :
    fderiv ℝ (mollify b h) z = mollify b (fderiv ℝ h) z := by
  let F := fun x y : Plane => b.normed volume y • h (x-y)
  let D := fun x y : Plane => b.normed volume y • fderiv ℝ h (x-y)
  have t (x : Plane) : Continuous (F x) :=
    b.continuous_normed.smul (c.continuous.comp (continuous_const.sub continuous_id))
  have k : HasCompactSupport (F z) :=
    b.hasCompactSupport_normed.smul_right (f':=fun y => h (z-y))
  have u : Continuous (D z) :=
    b.continuous_normed.smul ((c.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id))
  have q : HasFDerivAt (fun x => ∫ y, F x y) (∫ y, D z y) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=F) (F':=D)
      (s:=univ) univ_mem (Eventually.of_forall fun x => (t x).aestronglyMeasurable)
      ((t z).integrable_of_hasCompactSupport k) u.aestronglyMeasurable ?_
      ((b.integrable_normed (μ:=volume)).norm.mul_const C) ?_
    · filter_upwards with y
      intro x _
      unfold D
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (d _) (norm_nonneg _)
    filter_upwards with y
    intro x _
    have h' : HasFDerivAt (fun w => h (w-y)) (fderiv ℝ h (x-y)) x :=
      ((c.differentiable (by norm_num) (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y))
    exact h'.const_smul (b.normed volume y)
  exact q.fderiv

theorem mollify_error [CompleteSpace X] (b : ContDiffBump (0 : Plane))
    {h : Plane → X} (c : Continuous h) {K : ℝ} (p : 0 ≤ K)
    (l : ∀ x y, ‖h x-h y‖ ≤ K * ‖x-y‖) (z : Plane) :
    ‖h z - mollify b h z‖ ≤ K * b.rOut := by
  rw [← dist_eq_norm,dist_comm]
  apply ContDiffBump.dist_normed_convolution_le c.aestronglyMeasurable
  intro x hx
  rw [mem_ball,dist_eq_norm] at hx
  rw [dist_eq_norm]
  exact (l x z).trans (mul_le_mul_of_nonneg_left hx.le p)

theorem approximate {h : Plane → ℝ} (c : ContDiff ℝ 2 h) (p : Periodic h)
    (ε : ℝ) (pe : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧ Periodic g ∧ Close h g ε := by
  obtain ⟨A,a,_,l⟩ := periodic_diff_bounds (c.of_le (by norm_num)) p.first p.second
  obtain ⟨B,e,d,m⟩ := periodic_diff_bounds (c.fderiv_right (by norm_num))
    (deriv_period p).1 (deriv_period p).2
  let r := ε / (A+B)
  have pr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:Plane) := ⟨r/2,r,by positivity,by linarith⟩
  refine ⟨mollify b h,mollify_smooth _ c.continuous,mollify_period _ p,fun z => ?_⟩
  have k : (A+B)*r = ε := mul_div_cancel₀ _ (by positivity)
  rw [mollify_deriv b c d]
  exact ⟨(mollify_error b c.continuous a.le l z).trans (show A*r ≤ ε by nlinarith),
    (mollify_error b (c.continuous_fderiv (by norm_num)) e.le m z).trans
      (show B*r ≤ ε by nlinarith)⟩

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
