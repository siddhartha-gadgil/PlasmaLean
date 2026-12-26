/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRecoveredVacuum
public import PlasmaLean.Design.CircularMovingGraphMovedTrace
public import PlasmaLean.Design.CircularMovingGraphClosedSides

/-! # Detecting the physical normal component by localized flux tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {D : Set Space}

private theorem cell_zero_of_nonneg {f : AnglePoint → ℝ} (cf : Continuous f)
    (nonneg : ∀ q ∈ angularCell, 0 ≤ f q) (e : (∫ q, f q ∂cellMeasure) = 0) :
    ∀ q ∈ angularCell, f q = 0 := by
  have m : cellMeasure = (volume : Measure AnglePoint).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  have ae : ∀ᵐ q ∂cellMeasure, 0 ≤ f q := by
    rw [m]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono nonneg
  have zero := (integral_eq_zero_iff_of_nonneg_ae ae (cell_integrable cf)).mp e
  rw [m] at zero
  exact Measure.eqOn_of_ae_eq zero cf.continuousOn continuousOn_const (by
    rw [angularCell,interior_prod_eq,interior_Icc,closure_prod_eq,closure_Ioo two_pi_pos.ne])


theorem RegularMove.detect_normal (h : RegularMove Ψ) (i : CurvedFace)
    (op : IsOpen D) (sub : range (movedPoint Ψ i) ⊆ D) (cw : ContDiff ℝ 2 W)
    (van : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      movedFlux Ψ i (fun x => φ x • W x) = 0) :
    ∀ q, ⟪W (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 := by
  let g := fun q => ⟪W (movedPoint Ψ i q),movedNormal Ψ i q⟫
  have cg : ContDiff ℝ 2 g := (cw.comp ((h.point_smooth i).of_le (by norm_num))).inner ℝ
    ((h.normal_smooth i).of_le (by norm_num))
  have per (p q) (e : i.toTestFace.map p = i.toTestFace.map q) : g p = g q := by
    simp only [g,movedPoint,e,movedNormal_descends Ψ i p q e]
  obtain ⟨φ,c,k,d,t⟩ := h.trace i (n := 2) (by norm_num) cg per op.isClosed_compl
    (disjoint_left.mpr fun _ m e => m (sub e))
  have s : tsupport φ ⊆ D := fun _ m => Classical.byContradiction fun n => disjoint_left.mp d n m
  have z : (∫ q, movedArea Ψ i q * (g q * g q) ∂cellMeasure) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (van φ c k s)
    filter_upwards with q
    rw [h.flux_eq,real_inner_smul_left,t]
  intro p
  obtain ⟨q,m,e⟩ := i.tube_cell 0 p
  have same : i.toTestFace.map q = i.toTestFace.map p := by
    simpa [CurvedFace.tube,CurvedFace.ray] using e
  have eq := cell_zero_of_nonneg ((h.area_smooth i).continuous.mul
    (cg.continuous.mul cg.continuous)) (fun q _ =>
      mul_nonneg (h.area_pos i q).le (mul_self_nonneg _)) z q m
  change movedArea Ψ i q * (g q * g q) = 0 at eq
  rw [per q p same] at eq
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (h.area_pos i q).ne')

theorem NoFlux.integral_div (nf : NoFlux U D W) (mu : MeasurableSet U)
    (reg : U ⊆ closure (interior U)) (op : IsOpen D) (cw : ContDiff ℝ 2 W)
    (vac : VacuumField (interior U ∩ D) W)
    {φ : Space → ℝ} (cp : ContDiff ℝ 2 φ) (kp : HasCompactSupport φ) (sub : tsupport φ ⊆ D) :
    (∫ x in U, fieldDiv (fun y => φ y • W y) x) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (nf φ cp kp sub)
  filter_upwards [ae_restrict_mem mu] with x hx
  rw [fieldDiv_smul (cp.differentiable (by norm_num) x) (cw.differentiable (by norm_num) x),
    real_inner_comm,inner_gradient_left]
  have z : φ x * fieldDiv W x = 0 := by
    by_cases m : x ∈ tsupport φ
    · have a : EqOn (fieldDiv W) 0 (interior U ∩ D) := vac.div_eq_zero
      exact mul_eq_zero_of_right _ (a.closure
        (continuous_fieldDiv (cw.of_le (by norm_num))) continuous_const
        (op.closure_inter ⟨reg hx,sub m⟩))
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport m) _
  rw [z,add_zero]
  rfl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
