/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianDifference
public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianGraph

/-! # Strong Sobolev convergence of the physical Gaussian collar lifts -/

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
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {i : CurvedFace} {N : Set Space} {d : ℝ} {χ : ℝ → ℝ}
  {g : Label}

def lift (i : CurvedFace) (d : ℝ) (χ : ℝ → ℝ) (g : Label) (S : Finset FaceMode) :=
  extend i d χ (loadCoeff (WallL2.approx g S))

theorem Zone.test (h : Zone i N d) (z : Cut χ d) (g : Label) (S : Finset FaceMode) :
    Test (lift i d χ g S) := by
  obtain ⟨a,b,_⟩ := h.regularity z (fast g S)
  exact ⟨a,b⟩

def samples (h : Zone i N d) (z : Cut χ d) (g : Label) (S : Finset FaceMode) :=
  (h.test z g S).jet

theorem Zone.cauchy (h : Zone i N d) (z : Cut χ d) (a : Finite g) :
    CauchySeq (samples h z g) := by
  obtain ⟨C,p,b⟩ := h.estimate z
  let e := fun S => C * (halfCost (loadCoeff g) - halfCost (loadCoeff (WallL2.approx g S)))
  have t : Tendsto (fun S => √(e S)) atTop (𝓝 0) := by
    simpa [e] using (a.tail.const_mul C).sqrt
  refine cauchySeq_of_le_tendsto_0' _ ?_ t
  intro S T l
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  refine (pair_bound _).trans ?_
  rw [samples,samples,← Test.jet_sub,Test.size,lift,lift,
    ← extend_sub (fast g S) (fast g T)]
  refine (b _ ((fast g S).sub (fast g T))).trans ?_
  rw [trunc_difference g l]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (a.cost T) le_rfl) p

theorem Zone.complete (h : Zone i N d) (z : Cut χ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Label, Finite g → ∃ U : Pair,
      Tendsto (samples h z g) atTop (𝓝 U) ∧ size U ≤ C * halfCost (loadCoeff g) := by
  obtain ⟨C,p,b⟩ := h.estimate z
  refine ⟨C,p,?_⟩
  intro f u
  obtain ⟨U,l⟩ := cauchySeq_tendsto_of_complete (h.cauchy z u)
  refine ⟨U,l,le_of_tendsto ((size_cont.tendsto U).comp l) ?_⟩
  filter_upwards with S
  change size (samples h z f S) ≤ _
  rw [samples,Test.size]
  exact (b _ (fast f S)).trans (mul_le_mul_of_nonneg_left (u.cost S) p)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
