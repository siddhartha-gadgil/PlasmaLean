/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianLift
public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianTotal

/-! # Curved-space first-order estimates for an arbitrary admissible width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {i : CurvedFace} {N : Set Space} {d : ℝ}

def density (f : Space → ℝ) (x : Space) :=
  ‖f x‖^2 + ‖_root_.gradient f x‖^2

def energy (f : Space → ℝ) := ∫ x, density f x

theorem density_cont {f : Space → ℝ} (c : ContDiff ℝ 1 f) : Continuous (density f) :=
  (c.continuous.norm.pow 2).add (((InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (c.continuous_fderiv one_ne_zero)).norm.pow 2)

theorem density_out {f : Space → ℝ} {x : Space} (h : x ∉ tsupport f) : density f x = 0 := by
  have a : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  simp [density,_root_.gradient,a.fderiv_eq,a.eq_of_nhds]

theorem angular_le {F : BoxPoint → ℂ} (c : ContDiff ℝ ∞ F) (p : BoxPoint) :
    angularDensity (Complex.reCLM ∘ F) p ≤
      ‖fderiv ℝ F p (1,0)‖^2 + ‖fderiv ℝ F p (0,1,0)‖^2 + ‖fderiv ℝ F p (0,0,1)‖^2 := by
  have e (v : BoxPoint) : (fderiv ℝ (Complex.reCLM ∘ F) p v)^2 ≤ ‖fderiv ℝ F p v‖^2 := by
    rw [(Complex.reCLM.hasFDerivAt.comp p
      (c.differentiable (by simp) p).hasFDerivAt).fderiv,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  exact add_le_add (add_le_add (e _) (e _)) (e _)

theorem Zone.price (h : Zone i N d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : BoxPoint → ℂ), ContDiff ℝ ∞ F →
      (∀ t, Periodic (fun q => (F (t,q)).re)) →
      (∀ p : BoxPoint, d ≤ |p.1| → (F p).re = 0) →
      energy (transplant i d (Complex.reCLM ∘ F)) ≤
        C * ∫ p in cellBand d, boxFirst (Function.curry F) p := by
  obtain ⟨A,pA,k⟩ := h.bulk
  obtain ⟨B,pB,l⟩ := h.grad
  refine ⟨A*(1+B),by positivity,?_⟩
  intro F c m z
  let f := transplant i d (Complex.reCLM ∘ F)
  have cf : ContDiff ℝ 1 f := (h.regular (Complex.reCLM.contDiff.comp c) m z).of_le (by simp)
  have d₀ := density_cont cf
  have b := k (density f) d₀ (fun x => by unfold density; positivity)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => density_out (fun s => hx (h.support (u := Complex.reCLM ∘ F) z s)))] at b
  refine b.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pA.le
  rw [← integral_const_mul]
  have cp := compact_cellBand d
  have co : Continuous (boxFirst (Function.curry F)) :=
    boxFirst_continuous (c.of_le (by simp))
  refine setIntegral_mono_on
    ((d₀.comp (i.tube_analytic i.normal_analytic).continuous).continuousOn.integrableOn_compact cp)
    ((continuous_const.mul co).continuousOn.integrableOn_compact cp) cp.measurableSet ?_
  intro p hp
  have sm : |p.1| < 2*d := (abs_le.mpr hp.1).trans_lt (by linarith [h.pos])
  have e : f ∘ i.tube =ᶠ[𝓝 p] Complex.reCLM ∘ F := by
    filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds sm)] with w hw
    exact h.local_value m w hw
  have vg : ‖_root_.gradient f (i.tube p)‖^2 ≤ B * boxFirst (Function.curry F) p := by
    refine (l p hp f cf).trans (mul_le_mul_of_nonneg_left ?_ pB.le)
    unfold angularDensity
    rw [e.fderiv_eq]
    exact (angular_le c p).trans (le_add_of_nonneg_right (sq_nonneg _))
  have vf : ‖f (i.tube p)‖^2 ≤ boxFirst (Function.curry F) p := by
    change ‖(f ∘ i.tube) p‖^2 ≤ _
    rw [e.eq_of_nhds,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (F p)) 2).trans
      (le_add_of_nonneg_left (by positivity))
  exact (add_le_add vf vg).trans_eq (by rw [add_mul,one_mul])

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
