/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCompactEquilibrium

/-! # Continuity of area tests on a Banach space of pressure rows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace
open Newton





variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]


theorem area_continuous (i : CurvedFace) {h : Label} (ch : Continuous h)
    (r : AnglePoint → Y →L[ℝ] ℝ) (cr : ∀ y, Continuous (fun q => r q y)) :
    Continuous (fun y => weightedRow i h (fun q => r q y)) := by
  let g : angularCell → Y →L[ℝ] ℝ := fun q => (i.area q * h q) • r q
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have b (y : Y) : ∃ C, ∀ q, ‖g q y‖ ≤ C := by
    have c : Continuous (fun q => i.area q * h q * r q y) :=
      ((jac_cont i.toClockFace).mul ch).mul (cr y)
    obtain ⟨C,hC⟩ := cp.bddAbove_image c.norm.continuousOn
    exact ⟨C, fun q => hC (mem_image_of_mem _ q.property)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := g) b
  let a : ℝ →ₗ[ℝ] Label := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight h
  have ca (x) : Continuous (a x) := continuous_const.smul ch
  let f := facePairing i a r ca cr 1
  have e (y) : f y = weightedRow i h (fun q => r q y) := by
    change weightedRow i ((1:ℝ) • h) _ = _
    rw [one_smul]
  have m : cellMeasure = (volume : Measure AnglePoint).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  simp_rw [← e]
  refine (f.mkContinuous (C * volume.real angularCell) ?_).continuous
  intro y
  rw [e,weightedRow,m,mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const cp.measure_lt_top
  intro q hq
  exact (g ⟨q,hq⟩).le_of_opNorm_le (hC _) y

end PlasmaLean.Circular.CoilControl.SmoothBoundary
