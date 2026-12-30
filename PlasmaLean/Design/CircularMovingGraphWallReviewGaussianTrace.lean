/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianLimit

/-! # The value and vanishing normal derivative of the Gaussian series -/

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

variable {a : FaceMode → ℂ} {χ : ℝ → ℝ} {d : ℝ} {g : Label}

theorem Cut.real_part (χ : ℝ → ℝ) (a : FaceMode → ℂ) :
    collar χ a = Complex.reCLM ∘ pad χ (raw a) := by
  funext p
  simp [pad,collar]

theorem rapid.periodic (h : rapid a) (χ : ℝ → ℝ) (t : ℝ) :
    Periodic (fun q => collar χ a (t,q)) := by
  have k (q : Plane) : Tendsto (fun S => (sheet χ S a t q).re) atTop
      (𝓝 (collar χ a (t,q))) := by
    rw [Cut.real_part]
    exact (Complex.reCLM.continuous.tendsto _).comp (h.pointwise χ (t,q))
  have m (S : Finset FaceMode) : Periodic (fun q => (sheet χ S a t q).re) :=
    facePoly_real_periodic _ _
  constructor
  · intro x y
    exact tendsto_nhds_unique (k _) ((k (x,y)).congr'
      (Eventually.of_forall fun S => ((m S).first _ _).symm))
  intro x y
  exact tendsto_nhds_unique (k _) ((k (x,y)).congr'
    (Eventually.of_forall fun S => ((m S).second _ _).symm))

theorem Cut.trace (h : Cut χ d) (c : ContDiff ℝ ∞ g) (p : Periodic g) (q : Plane) :
    collar χ (loadCoeff g) (0,q) = g q := by
  obtain ⟨x,rfl⟩ := synthesis_inversion (by norm_num : 4 ≤ 4) c.continuous p
    (realLoad_summable 4 c p)
  have e (k) : mode (loadCoeff (synthesis 4 x)) k (0,q) = harmonicTerm 4 x k q := by
    rw [mode,loadCoeff_synthesis (by norm_num : 4 ≤ 4)]
    simp [dampedWave,gauss,radial,angular,harmonicTerm]
  simp only [collar,raw,e,h.center.eq_of_nhds,one_mul,← synthesis_complex,Complex.ofReal_re]

theorem Cut.normal (h : Cut χ d) (a : FaceMode → ℂ) (q : Plane) :
    deriv (fun t => collar χ a (t,q)) 0 = 0 := by
  let f := fun t => collar χ a (t,q)
  have e : (fun t => f (-t)) =ᶠ[𝓝 0] f := by
    filter_upwards [h.center,h.reversed.center] with t ht hn
    have m (k) : mode a k (-t,q) = mode a k (t,q) := by
      simp [mode,dampedWave,gauss,radial,angular]
    change χ (-t) = 1 at hn
    simp only [f,collar,raw,ht,hn,m]
  have z := e.deriv_eq
  rw [deriv_comp_neg,neg_zero] at z
  exact neg_eq_self.mp z

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
