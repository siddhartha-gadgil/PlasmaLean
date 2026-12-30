/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianPhysical

/-! # Explicit Gaussian collar extension in physical space -/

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

/-- The collar can be prescribed to lie in any open neighbourhood N.
All smaller widths and all smooth cutoffs at the chosen width are admitted. -/
theorem classical {i : CurvedFace} {N : Set Space}
    (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N) :
    ∃ δ > (0:ℝ), ∀ d ∈ Ioc (0:ℝ) δ, ∀ χ, Cut χ d →
    ∃ C > (0:ℝ), ∀ g : Label, ContDiff ℝ ∞ g → Periodic g →
      let f := extend i d χ (loadCoeff g)
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ N ∧
      (∀ q t, |t| < 2*d → f (i.toTestFace.map q + t • i.N q) =
        χ t * (∑' k, loadCoeff g k * (multiplier t k : ℂ) * faceWave k q).re) ∧
      (∀ q, f (i.toTestFace.map q) = g q ∧
        deriv (fun t : ℝ => f (i.toTestFace.map q + t • i.N q)) 0 = 0) ∧
      √(energy f) ≤ C * √(halfCost (loadCoeff g)) := by
  obtain ⟨δ,p,s⟩ := zone op sub
  refine ⟨δ,p,?_⟩
  intro d t χ z
  have h := s d t
  obtain ⟨M,pM,e⟩ := h.estimate z
  refine ⟨√(M+1),by positivity,?_⟩
  intro g c v
  have m : rapid (loadCoeff g) := fun n => loadCoeff_summable n c v
  obtain ⟨r,k,n⟩ := h.regularity z m
  refine ⟨r,k,n,fun q _ u => h.formula m χ q u,h.boundary z c v,?_⟩
  rw [← Real.sqrt_mul (by positivity : 0 ≤ M+1)]
  apply Real.sqrt_le_sqrt
  exact (e _ m).trans (mul_le_mul_of_nonneg_right (by linarith)
    (tsum_nonneg (bill_nonneg _)))

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
