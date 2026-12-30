/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationPull

/-! # Uniform magnetic error in a cell with an arbitrary square-integrable increment -/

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

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

variable {K R : ℝ}

open Bulk

theorem Extension.bulk (a : Extension D B A) (s : Side D B) (b : Uniform D B p K)
    (k : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Space → Space} {Φ : Space ≃ₜ Space} {h : ℝ},
      Chart W V Φ → Size V h → h ≤ 1 → K*h ≤ 1/2 → ∀ {X : Space → Space},
      NullFlux D X → |remainder D Φ B A X - Load.energy D (response V B X)| ≤
        C*(h*Load.energy D (response V B X) + h^3) := by
  obtain ⟨R,r,g⟩ := uniform_second s.cp a.smooth
  let c := Bulk.budget K (Bulk.price K R)
  have pc : 0 < c := by unfold c Bulk.budget; positivity
  have vd : 0 ≤ volume.real D := by positivity
  refine ⟨c*(1+volume.real D),by positivity,?_⟩
  intro V Φ h w z l m X u
  have ph := (norm_nonneg _).trans (z 0).1
  have cv := regular w
  obtain ⟨i,e⟩ := cost_mem w s a u
  have t : IntegrableOn (fun y => ‖response V B X y‖^2) D :=
    square_int (u.mem.add (frozen_mem s (cv.of_le (by norm_num))))
  have point (x : Space) (hx : x ∈ D) :
      |costAt V B X A x - ‖response V B X x‖^2| ≤ c*(h*‖response V B X x‖^2 + h^3) := by
    have d := b cv z l x hx
    have j : 1/2 ≤ pathJac V 1 x := by linarith only [m,(abs_le.mp d.jac).1]
    have y : |pathJac V 1 x| ≤ 2 := by
      rw [abs_of_pos (w.pos _)]
      linarith only [m,(abs_le.mp d.jac).2]
    refine Bulk.cost k (by unfold Bulk.price; positivity) ph l j d.jac
      (Bulk.defect_bound s d ph k y hx (cv.differentiable (by norm_num) _) X ?_)
    have aux := g x (subset_closure hx) (x+V x) (by
      rw [add_sub_cancel_left]
      exact (z x).1.trans l)
    rw [add_sub_cancel_left,a.same (subset_closure hx),a.jet (subset_closure hx)] at aux
    exact aux.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (z x).1 _) r)
  rw [e,Load.energy,← integral_sub i t]
  have j := (t.const_mul h).add (side_const s (h^3))
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (i.sub t).abs (j.const_mul c)
      ((ae_restrict_mem s.md).mono point)).trans ?_)
  erw [integral_const_mul,integral_add (t.const_mul h) (side_const s (h^3)),
    integral_const_mul,setIntegral_const,smul_eq_mul]
  have b₀ : 0 ≤ ∫ x in D, ‖response V B X x‖^2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg pc.le vd) ph) b₀,
    mul_nonneg pc.le (pow_nonneg ph 3)]

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
