/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianSliceValue

/-! # Explicit Gaussian extension of all half-order boundary labels -/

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

/-- H¹ is realized by completion in L² of a function and its gradient.
Here the approximating functions are fixed explicitly as the symmetric
Fourier truncations. The derivative at the boundary is understood as a
limit in negative half order, which is meaningful also for rough labels. -/
theorem half {i : CurvedFace} {N : Set Space} (op : IsOpen N)
    (sub : range i.toTestFace.map ⊆ N) :
    ∃ δ > (0:ℝ), ∀ d ∈ Ioc (0:ℝ) δ, ∀ χ, Cut χ d → ∃ C > (0:ℝ),
    ∀ g : Label, Finite g → ∃ (h : Zone i N d) (z : Cut χ d) (U : Pair),
      Tendsto (samples h z g) atTop (𝓝 U) ∧ √(size U) ≤ C * √(halfCost (loadCoeff g)) ∧
      U.1 =ᵐ[volume] extend i d χ (loadCoeff g) ∧
      (∃ K : Set Space, IsCompact K ∧ K ⊆ N ∧ ∀ᵐ x : Space, x ∉ K → U.1 x = 0) ∧
      (∀ q : Plane, ∀ t : ℝ, t ≠ 0 → |t| < 2*d →
        ∃ y : ℂ, HasSum (fun k => coeff χ (loadCoeff g) t k * faceWave k q) y ∧
          extend i d χ (loadCoeff g) (i.toTestFace.map q + t • i.N q) = y.re) ∧
      Tendsto (fun S => WallL2.mass (WallL2.approx g S - g)) atTop (𝓝 0) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Summable (traceBill χ (loadCoeff g) t) ∧
        Summable (normalBill χ (loadCoeff g) t)) ∧
      Tendsto (discrepancy χ (loadCoeff g)) (𝓝 0) (𝓝 0) ∧
      Tendsto (quotient χ (loadCoeff g)) (𝓝 0) (𝓝 0) := by
  obtain ⟨δ,p,s⟩ := zone op sub
  refine ⟨δ,p,?_⟩
  intro d t χ z
  have h := s d t
  obtain ⟨M,pM,e⟩ := h.complete z
  refine ⟨√(M+1),by positivity,?_⟩
  intro g a
  obtain ⟨U,l,b⟩ := e g a
  refine ⟨h,z,U,l,?_,a.value h z l,a.support h z l,fun q _ => a.slice h χ q,
    WallL2.approx_limit a.1,a.trace z⟩
  rw [← Real.sqrt_mul (by positivity : 0 ≤ M+1)]
  exact Real.sqrt_le_sqrt (b.trans (mul_le_mul_of_nonneg_right (by linarith)
    (tsum_nonneg (bill_nonneg _))))

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
