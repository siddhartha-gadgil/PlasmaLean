/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadShift
public import PlasmaLean.Design.CircularMovingRealLoad
public import PlasmaLean.Design.CircularWallParsevalFull
public import PlasmaLean.Design.CircularMovingGraphMovedCost

/-! # Full Parseval bound for an arbitrary continuous trace -/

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


def traceMass (h : Label) := faceCost (fun q => (h q : ℂ))

theorem trace_parseval (h : Label) :
    SmoothBoundary.cell (fun q => h q ^ 2) = (2*π)^2 * traceMass h := by
  rw [traceMass,faceCost_real,SmoothBoundary.cell]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  field_simp

theorem trace_sum {h : Label} (c : Continuous h) :
    HasSum (fun k => ‖loadCoeff h k‖^2) (traceMass h) := by
  have a := (Equiv.neg FaceMode).hasSum_iff.mpr
    (face_full (ρ := fun q => (h q : ℂ)) (Complex.continuous_ofReal.comp c))
  simpa only [loadCoeff,Equiv.neg_apply,Function.comp_def,Pi.mul_def,faceWave_neg,traceMass] using a

theorem full_shift (i : CurvedFace) {J : Label} (cj : Continuous J) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : Label), Continuous h →
      weightedRow i h h - potential J h ≤ D * traceMass h := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ca : Continuous i.area := jac_cont i.toClockFace
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn (ca.sub cj).continuousOn
  refine ⟨|M| * (2*π)^2,by positivity,?_⟩
  intro h ch
  have parseval := trace_parseval h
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

theorem load_band (N : ℝ) :
    ∃ L : Finset FaceMode, ∀ k : FaceMode, R k 0 < N → k ∈ L := by
  obtain ⟨n,hn⟩ := exists_int_gt N
  refine ⟨(Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n),?_⟩
  intro k hk
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at hk
  have b₁ : |(k.1 : ℝ)| ≤ n := by linarith [abs_nonneg (k.2 : ℝ)]
  have b₂ : |(k.2 : ℝ)| ≤ n := by linarith [abs_nonneg (k.1 : ℝ)]
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact_mod_cast And.intro (abs_le.mp b₁) (abs_le.mp b₂)


theorem absorb {h : Label} (ch : Continuous h) {C D E : ℝ}
    (zero : ∀ k, R k 0 < 2*C*D → loadCoeff h k = 0)
    (bd : ∀ S, modeMass S (loadCoeff h) ≤ C * (E + D*traceMass h)) :
    ∀ S, modeMass S (loadCoeff h) ≤ 2*C * E := by
  have small : 2*C*D * traceMass h ≤ C * (E + D*traceMass h) := by
    apply le_of_tendsto ((trace_sum ch).mul_left (2*C*D))
    apply Eventually.of_forall
    intro S
    apply le_trans _ (bd S)
    apply Finset.sum_le_sum
    intro k _
    by_cases low : R k 0 < 2*C*D
    · simp [zero k low]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt low) (sq_nonneg _)
  intro S
  linarith only [small,bd S]

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
