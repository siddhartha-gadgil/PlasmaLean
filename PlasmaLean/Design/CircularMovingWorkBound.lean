/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCrossWork
public import PlasmaLean.Design.CircularMovingCrossGauss
public import PlasmaLean.Design.CircularMovingPolyMassUpper

/-! # Boundary work estimates from three scalar lifts -/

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

open scoped RealInnerProductSpace

/-- A local flux estimate on tests vanishing on the other interface. -/
def CrossControl (i j : CurvedFace) (Y : Space → Space) (E : ℝ) :=
  ∀ {f : Space → ℝ}, ContDiff ℝ 2 f → HasCompactSupport f →
    (∀ q, f (j.toTestFace.map q) = 0) → ∀ e : Space, ‖e‖ = 1 →
    (∫ q, flux i (fun y => f y • cross (Y y) e) q ∂cellMeasure)^2 ≤ dirichlet f * E

/-- A uniform fraction of the total energy absorbs the work on each side. -/
def WorkBound (i j : CurvedFace) (B : Space → Space) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
    (∀ q, facePoly S a q = (h q : ℂ)) → ∀ (Y : Space → Space) (E : ℝ),
      Continuous Y → 0 ≤ E → CrossControl i j Y E →
      |shapeWork i B h Y| ≤ E / 8 + C * modeMass S a

theorem work_bound (i j : CurvedFace) {B : Space → Space}
    (cb : Continuous (B ∘ i.toTestFace.map))
    (tan : ∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0)
    (lift : i.CrossLift j B) : WorkBound i j B := by
  obtain ⟨C,pC,make⟩ := lift
  refine ⟨6*C,by positivity,?_⟩
  intro S a h rep Y E cy pe ctl
  obtain ⟨Z,cz,kz,van,tr,b⟩ := make S a h rep
  have ch : ContDiff ℝ 1 h := by
    simpa only [rep,Complex.ofReal_re] using (facePoly_real_smooth S a (n := 1))
  rw [cross_work i cb cy ch.continuous tan tr]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ k : Fin 3, (E/24 + 6 * dirichlet (Z k)))
  · apply Finset.sum_le_sum
    intro k _
    have g := ctl (cz k) (kz k) (van k) (coordVec k) (by simp [coordVec])
    have p : 0 ≤ dirichlet (Z k) := integral_nonneg fun _ => sq_nonneg _
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [g,sq_nonneg (E/24 - 6 * dirichlet (Z k))]
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const]
    norm_num
    linarith

theorem CurvedFace.work_bound_X (i j : CurvedFace)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) :
    WorkBound i j i.X := by
  refine work_bound i j ?_ ?_ (i.cross_lift_X j off)
  · have e : i.X ∘ i.toTestFace.map =
        fun q => fderiv ℝ i.toTestFace.map q (i.U q) := funext fun q => (i.components.1 q).symm
    rw [e]
    exact i.ak.fderiv.continuous.clm_apply i.frame.choose_spec.choose_spec.1.continuous
  · intro q
    rw [← i.components.1]
    exact i.normal _ _

theorem CurvedFace.work_bound_Y (i j : CurvedFace)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) :
    WorkBound i j i.Y := by
  refine work_bound i j ?_ ?_ (i.cross_lift_Y j off)
  · have e : i.Y ∘ i.toTestFace.map =
        fun q => fderiv ℝ i.toTestFace.map q (i.V q) := funext fun q => (i.components.2 q).symm
    rw [e]
    exact i.ak.fderiv.continuous.clm_apply i.frame.choose_spec.choose_spec.2.1.continuous
  · intro q
    rw [← i.components.2]
    exact i.normal _ _

end Persist
end PlasmaLean.Circular.Construction.Flow
