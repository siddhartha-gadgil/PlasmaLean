/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationBulkCell
public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationMaterial

/-! # The bulk discrepancy error, uniform over pressure exponents and all admissible data -/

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

private theorem aggregate {A B C a b c f g j h : ℝ}
    (p : 0 < A) (q : 0 < B) (r : 0 < C) (u : 0 ≤ f) (v : 0 ≤ g) (w : 0 ≤ j)
    (z : 0 ≤ h) (d : |a-f| ≤ A*(h*f+h^3)) (e : |b-g| ≤ B*(h*g+h^3))
    (k : |c-j| ≤ C*(h*j+h^3)) :
    |a+b+c-(f+g+j)| ≤ (A+B+C)*(h*(f+g+j)+h^3) := by
  rw [show a+b+c-(f+g+j) = a-f+(b-g)+(c-j) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add d e)) k).trans
  linarith only [show 0 ≤ A*h*(g+j) by positivity,
    show 0 ≤ B*h*(f+j) by positivity,show 0 ≤ C*h*(f+g) by positivity]

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


include u

/-- Uniform bulk error of the calibrated physical field. Both the exact
identity and its approximation use the same extensions and the same trial. -/
theorem Fields.shapeerror (a : Fields v H W) :
    ∃ η₀ ∈ Ioo (0:ℝ) 1, ∃ h₁ ∈ Ioc (0:ℝ) (min 1 η₀), ∃ C₁ > (0:ℝ),
      ∀ {V : Space → Space} {Φ : Space ≃ₜ Space} {h : ℝ},
      Chart W V Φ → tsupport V ⊆ W → Size V h →
      (h ≤ η₀ → a.Exact Φ V μ p q) ∧
      (h ≤ h₁ → ∀ γ : ℝ, ∀ t : Trial v W γ,
        |a.discrepancy Φ t - t.field H V| ≤ C₁*(h*t.field H V + h^3)) := by
  obtain ⟨r,pr,i⟩ := a.calibration u
  obtain ⟨L,l,e,f,g⟩ := (compatible u).exists
  obtain ⟨A,p,x⟩ := a.inner.bulk (W := W) (inner_side v) e l
  obtain ⟨B,q,y⟩ := a.shell.bulk (W := W) (middle_side u) f l
  obtain ⟨C,s,z⟩ := a.outer.bulk (W := W) (outer_side u) g l
  have r₀ := pr.1
  refine ⟨r,pr,min (min 1 r) ((1/2)/(L+1)),⟨by positivity,min_le_left _ _⟩,
    A+B+C,by positivity,?_⟩
  intro V Φ h w m n
  refine ⟨i w m n,?_⟩
  intro d γ t
  have ph := (norm_nonneg _).trans (n 0).1
  have hh := (le_min_iff.mp (le_min_iff.mp d).1).1
  have k : L*h ≤ 1/2 := by
    linarith only [ph,(le_div_iff₀ (show 0 < L+1 by positivity)).mp (le_min_iff.mp d).2]
  exact aggregate p q s (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) ph
    (x w n hh k t.inner.null) (y w n hh k t.middle.null) (z w n hh k t.outer)

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
