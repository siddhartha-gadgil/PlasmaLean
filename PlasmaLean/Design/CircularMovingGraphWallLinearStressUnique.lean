/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCriterion

/-! # Uniqueness of the interior strain pair measured in the graph domain -/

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

namespace Stress
open Audit


variable {D : Set Space} {B : Space → Space}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Almost-everywhere interior support rules out boundary concentrations in L². -/
theorem test_zero (cp : IsCompact (closure D)) (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    {x : L2box D E} (test : ∀ A : Space → E, ContDiff ℝ 1 A → tsupport A ⊆ interior D →
      (∫ y in D, ⟪x y,A y⟫) = 0) : x = 0 := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt cp.measure_lt_top⟩
  have it : IntegrableOn (fun y => x y) D := (Lp.memLp x).integrable (by norm_num)
  have z : ∀ᵐ y ∂volume, y ∈ interior D → x y = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (it.locallyIntegrableOn.mono_set interior_subset)
    intro φ c k s
    have sub := s.trans interior_subset
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@sub y) hy),zero_smul])]
    have g : Integrable (fun y => φ y • x y) (volume.restrict D) := by
      obtain ⟨C,b⟩ := c.continuous.bounded_above_of_compact_support k
      exact it.bdd_smul C c.continuous.aestronglyMeasurable (Eventually.of_forall b)
    apply ext_inner_left ℝ
    intro e
    rw [inner_zero_right,← integral_inner g]
    let A := fun y => φ y • e
    have ca : ContDiff ℝ 1 A := (c.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).smul contDiff_const
    have sa : tsupport A ⊆ tsupport φ := by
      apply closure_mono
      exact fun y hy no => hy (by simp [A,show φ y = 0 from no])
    refine Eq.trans (integral_congr_ae ?_) (test A ca (sa.trans s))
    filter_upwards with y
    simp [A,real_inner_smul_right,real_inner_comm e]
  apply Lp.ext
  filter_upwards [ae,ae_restrict_of_ae z,Lp.coeFn_zero E 2 (volume.restrict D)] with y hy a b
  exact (a hy).trans b.symm

/-- Equality against interior vector tests determines an L² field. -/
theorem test_eq (cp : IsCompact (closure D)) (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    {x y : L2box D E} (test : ∀ A : Space → E, ContDiff ℝ 1 A → tsupport A ⊆ interior D →
      (∫ z in D, ⟪x z,A z⟫) = ∫ z in D, ⟪y z,A z⟫) : x = y := by
  apply sub_eq_zero.mp
  apply test_zero cp ae
  intro A c h
  rw [tested (mem cp c.continuous),inner_sub_left,← tested,← tested,test A c h,sub_self]

/-- The displacement determines both completed strain fields uniquely. -/
theorem unique (cp : IsCompact (closure D)) (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    {X Y : ShellL2 D} {d e : L2box D ℝ} {Q R : ShellL2 D}
    (a : WeakPair D B X d Q) (b : WeakPair D B Y e R) (h : X = Y) :
    d = e ∧ Q = R := by
  subst Y
  constructor
  · apply test_eq cp ae
    intro A c k
    exact add_left_cancel ((a.1 A c k).trans (b.1 A c k).symm)
  exact test_eq cp ae fun A c k => (a.2 A c k).trans (b.2 A c k).symm

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
