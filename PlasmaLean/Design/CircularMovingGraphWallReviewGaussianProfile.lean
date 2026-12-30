/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import PlasmaLean.Design.CircularMovingComplexLoads

public import PlasmaLean.Design.CircularMovingGraphAuditHalfLift
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTruncation

/-! # A Gaussian extension in the normal coordinate -/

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

def gauss (t : ℝ) := exp (-(t^2))

theorem gauss_smooth : ContDiff ℝ ∞ gauss := by unfold gauss; fun_prop

def χrev (χ : ℝ → ℝ) (t : ℝ) := χ (-t)

structure Cut (χ : ℝ → ℝ) (d : ℝ) : Prop where
  regular : ContDiff ℝ ∞ χ
  center : χ =ᶠ[𝓝 0] (fun _ => 1)
  outside : ∀ t, d ≤ |t| → χ t = 0

variable {χ : ℝ → ℝ} {d : ℝ}

theorem Cut.reversed (h : Cut χ d) : Cut (χrev χ) d := by
  refine ⟨h.regular.comp contDiff_neg,?_,?_⟩
  · exact h.center.comp_tendsto (by simpa using (continuous_neg.tendsto (0:ℝ)) :
      Tendsto (fun t => -t) (𝓝 (0:ℝ)) (𝓝 0))
  · intro t ht
    exact h.outside _ (by simpa using ht)

theorem Cut.compact (h : Cut χ d) : HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 d)
  intro t ht
  rw [mem_closedBall,Real.dist_eq,sub_zero]
  exact (not_le.mp (fun p => ht (h.outside _ p))).le

theorem gauss_decay :
    ∀ n : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ n gauss t‖ ≤ C := by
  let g : SchwartzMap ℝ ℂ := SchwartzMap.gaussian (b := ((1:ℝ):ℂ)) (by simp)
  have e : gauss = Complex.reCLM ∘ g := by
    rw [show ⇑g = _ from SchwartzMap.coe_gaussian_ofReal (V := ℝ) (c := 1) (by simp)]
    funext x
    simp only [Function.comp_apply,Complex.reCLM_apply,Complex.ofReal_re,
      Real.norm_eq_abs,sq_abs,one_mul]
    rfl
  intro n
  obtain ⟨M,m⟩ := g.decay 0 n
  refine ⟨‖Complex.reCLM‖ * M,?_⟩
  intro t
  rw [e,Complex.reCLM.iteratedFDeriv_comp_left (g.smooth ⊤).contDiffAt (by simp)]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (by simpa using m.2 t) (norm_nonneg _))

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
