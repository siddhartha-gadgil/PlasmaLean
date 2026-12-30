/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFDiv
public import PlasmaLean.Design.CircularMovingGraphWallReviewFParts

/-! # The coefficient of the first-order commutator has zero integral -/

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
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {L : ℝ≥0} {K : Space → ℝ} {b u : Space → Space}

def defect (K : Space → ℝ) (b : Space → Space) (x y : Space) : ℝ :=
  K (x-y) * fieldDiv b y + fderiv ℝ (test K x) y (b y - b x)

theorem defect_integrable (l : LipschitzWith L b) (c : ContDiff ℝ 1 K)
    (k : HasCompactSupport K) (x : Space) :
    Integrable (defect K b x) ∧ (∫ y, defect K b x y) = 0 := by
  let g := fun y => b y - b x
  have p : LipschitzWith L g := by
    intro a z
    simpa [g] using l a z
  have a := test_regular c x
  have j := test_compact k x
  have i : Integrable (fun y => K (x-y) * fieldDiv b y) :=
    (a.continuous.integrable_of_hasCompactSupport j).mul_bdd
      (div_measurable b).aestronglyMeasurable (ae_of_all _ (div_bound l))
  have d : Integrable (fun y => fderiv ℝ (test K x) y (g y)) :=
    ((a.continuous_fderiv one_ne_zero).clm_apply p.continuous
      ).integrable_of_hasCompactSupport (tested_compact j g)
  have e : fieldDiv g = fieldDiv b := by
    funext y
    simp only [g,fieldDiv,fderiv_sub_const]
  have h := parts p a j
  rw [e,integral_neg] at h
  refine ⟨i.add d,?_⟩
  change (∫ y, K (x-y) * fieldDiv b y + fderiv ℝ (test K x) y (g y)) = 0
  rw [integral_add i d]
  rw [add_comm]
  exact neg_eq_iff_add_eq_zero.mp h.symm

theorem defect_times (l : LipschitzWith L b) (c : ContDiff ℝ 1 K)
    (k : HasCompactSupport K) (m : MemLp u 2 volume) (x : Space) :
    Integrable (fun y => defect K b x y • u y) := by
  let g := fun y => b y - b x
  have a := test_regular c x
  have j := test_compact k x
  have h : Integrable (fun y => fieldDiv b y • K (x-y) • u y) :=
    (smooth_integrable m c.continuous k x).bdd_smul _
      (div_measurable b).aestronglyMeasurable (ae_of_all _ (div_bound l))
  have d : Integrable (fun y => fderiv ℝ (test K x) y (g y) • u y) :=
    (m.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((a.continuous_fderiv one_ne_zero).clm_apply (l.continuous.sub continuous_const))
      (tested_compact j g)
  simp only [defect,add_smul,mul_smul]
  exact (h.congr (ae_of_all _ fun _ => smul_comm _ _ _)).add d

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
