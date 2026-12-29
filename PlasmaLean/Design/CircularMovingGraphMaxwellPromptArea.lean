/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptDrop

/-! # Positive area and squared jumps on the corrected faces -/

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

open Forms Contract
open scoped Classical
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}


def sheetArea (F : Map3) : ℝ := ∫ q, faceJac F q ∂cellMeasure

theorem face_total : 0 < cellMeasure univ := by
  rw [cellMeasure,← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  positivity

theorem surface_positive (r : RegularMove Ψ) (i : CurvedFace) :
    0 < sheetArea (movedPoint Ψ i) := by
  have c : Continuous (faceJac (movedPoint Ψ i)) :=
    ConeGeometry.continuous_area ((r.point_smooth i).of_le (by norm_num))
  have p (q) : 0 < faceJac (movedPoint Ψ i) q := by rw [r.face_area]; exact r.area_pos i q
  rw [sheetArea,integral_pos_iff_support_of_nonneg (fun x => (p x).le) (cell_integrable c)]
  have h : Function.support (faceJac (movedPoint Ψ i)) = univ :=
    eq_univ_of_forall fun x => (p x).ne'
  rw [h]
  exact face_total

theorem surface_minimum (r : RegularMove Ψ) (i : CurvedFace)
    {J : Map3} (c : Continuous J) {s : ℝ} (u : 0 ≤ s) (h : ∀ q, s ≤ ‖J q‖) :
    sheetArea (movedPoint Ψ i) * s^2 ≤
      ∫ q, faceJac (movedPoint Ψ i) q * ‖J q‖ ^ 2 ∂cellMeasure := by
  have a : Continuous (faceJac (movedPoint Ψ i)) :=
    ConeGeometry.continuous_area ((r.point_smooth i).of_le (by norm_num))
  rw [sheetArea,← integral_mul_const]
  apply integral_mono ((cell_integrable a).mul_const _) (cell_integrable (a.mul (c.norm.pow 2)))
  intro q
  change faceJac (movedPoint Ψ i) q * s^2 ≤ faceJac (movedPoint Ψ i) q * ‖J q‖^2
  rw [r.face_area]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u (h q) _) (r.area_pos i q).le


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
