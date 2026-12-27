/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadBound
public import PlasmaLean.Design.CircularMovingGraphMovedCost

/-! # Finite-band reduction for a displaced interface with continuous potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Load

def potential (J h : Label) := ∫ q, J q * h q ^ 2 ∂cellMeasure

theorem shift (i : CurvedFace) {J : Label} (cj : Continuous J) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      weightedRow i h h - potential J h ≤ D * (∑ k ∈ S, ‖a k‖^2) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ca : Continuous i.area := jac_cont i.toClockFace
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn (ca.sub cj).continuousOn
  refine ⟨|M| * (2*π)^2,by positivity,?_⟩
  intro S a h eq
  have ch : Continuous h := by
    simpa only [Function.comp_def,eq,Complex.ofReal_re] using
      Complex.continuous_re.comp (facePoly_cont S a)
  have parseval : SmoothBoundary.cell (fun q => h q ^ 2) = (2*π)^2 * (∑ k ∈ S, ‖a k‖^2) := by
    simpa only [eq,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by norm_num : 2 ≠ 0),
      add_zero] using cell_face_parseval S a
  erw [weightedRow,potential,mul_assoc,← parseval,cell_eq (ch.pow 2),
    ← integral_const_mul,← integral_sub (cell_integrable ((ca.mul ch).mul ch))
      (cell_integrable (cj.mul (ch.pow 2)))]
  apply integral_mono_ae (cell_integrable (((ca.mul ch).mul ch).sub (cj.mul (ch.pow 2))))
    (cell_integrable (continuous_const.mul (ch.pow 2)))
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [m]
  filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
  have le : i.area q - J q ≤ |M| :=
    (le_abs_self _).trans ((b q hq).trans (le_abs_self _))
  change i.area q * h q * h q - J q * h q ^ 2 ≤ |M| * h q ^ 2
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right le (sq_nonneg (h q)))

private theorem band_cover (N : ℝ) :
    ∃ L : Finset FaceMode, ∀ k : FaceMode, R k 0 < N → k ∈ L := by
  obtain ⟨n,hn⟩ := exists_int_gt N
  refine ⟨(Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n),?_⟩
  intro k hk
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at hk
  have b₁ : |(k.1 : ℝ)| ≤ n := by linarith [abs_nonneg (k.2 : ℝ)]
  have b₂ : |(k.2 : ℝ)| ≤ n := by linarith [abs_nonneg (k.1 : ℝ)]
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact_mod_cast And.intro (abs_le.mp b₁) (abs_le.mp b₂)

variable {i j : CurvedFace} {U V : Plane → Plane}

/-- No smallness assumption on the zeroth-order potential. The exceptional
band depends on it, the two displaced tangent fields and the reference lift. -/
theorem load_high (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) {J : Label} (cj : Continuous J) :
    ∃ (L : Finset FaceMode) (C : ℝ), 0 < C ∧
      ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ k ∈ S, k ∈ L → a k = 0) →
      0 ≤ E → Test i j U h E → Test i j V h E →
      modeMass S a ≤ C * (E + potential J h) := by
  obtain ⟨C,pc,est⟩ := poly_bound off frame
  obtain ⟨D,pd,sh⟩ := shift i cj
  obtain ⟨L,band⟩ := band_cover (2*C*D)
  refine ⟨L,2*C,by positivity,?_⟩
  intro S a h E real zero pe tx ty
  have m := weightedRow_nonneg i h
  have up : ∀ W, Test i j W h E → Test i j W h (E + weightedRow i h h) := by
    intro W test u cu ku zu
    exact (test u cu ku zu).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right m) (integral_nonneg fun _ => sq_nonneg _))
  have e := est S a h _ real ⟨le_add_of_nonneg_left pe,up _ tx,up _ ty⟩
  have absorb : 2*C*D * (∑ k ∈ S, ‖a k‖^2) ≤ modeMass S a := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases low : R k 0 < 2*C*D
    · simp [zero k hk (band k low)]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt low) (sq_nonneg _)
  linarith only [absorb,e,mul_le_mul_of_nonneg_left (sh S a h real) pc.le]

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
