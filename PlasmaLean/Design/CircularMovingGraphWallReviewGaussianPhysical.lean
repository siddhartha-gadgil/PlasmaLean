/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianGeometry

/-! # Normal Gaussian extension with arbitrary smooth cutoff and exact boundary jets -/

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
  {a : FaceMode → ℂ}

def extend (i : CurvedFace) (d : ℝ) (χ : ℝ → ℝ) (a : FaceMode → ℂ) :=
  transplant i d (collar (χrev χ) a)

def multiplier (t : ℝ) (k : FaceMode) :=
  exp (-(t^2 * (1 + (k.1:ℝ)^2 + (k.2:ℝ)^2)))

theorem Zone.formula (h : Zone i N d) (m : rapid a) (χ : ℝ → ℝ)
    (q : Plane) {t : ℝ} (p : |t| < 2*d) :
    extend i d χ a (i.toTestFace.map q + t • i.N q) =
      χ t * (∑' k, a k * (multiplier t k : ℂ) * faceWave k q).re := by
  have e : i.toTestFace.map q + t • i.N q = i.tube (-t,q) := by
    simp [CurvedFace.tube,CurvedFace.ray]
  rw [e,extend,h.local_value (m.periodic _) _ (by simpa),collar]
  simp only [χrev,neg_neg,raw]
  congr 2
  apply tsum_congr
  intro k
  change a k * (gauss (halfWeight k * -t) • faceWave k q) = _
  simp only [Complex.real_smul,gauss,mul_pow,neg_sq,
    show halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 from Real.sq_sqrt (by positivity)]
  rw [mul_comm _ (t^2),multiplier,mul_assoc]

theorem Zone.boundary (h : Zone i N d) (z : Cut χ d) {g : Label} (c : ContDiff ℝ ∞ g)
    (p : Periodic g) (q : Plane) :
    extend i d χ (loadCoeff g) (i.toTestFace.map q) = g q ∧
    deriv (fun t : ℝ => extend i d χ (loadCoeff g)
      (i.toTestFace.map q + t • i.N q)) 0 = 0 := by
  have m : rapid (loadCoeff g) := fun n => loadCoeff_summable n c p
  let f := fun t : ℝ => collar (χrev χ) (loadCoeff g) (t,q)
  have e : (fun t : ℝ => extend i d χ (loadCoeff g)
      (i.toTestFace.map q + t • i.N q)) =ᶠ[𝓝 0] fun t => f (-t) := by
    have pd : |-(0:ℝ)| < 2*d := by simp [h.pos]
    filter_upwards [continuous_neg.abs.continuousAt.eventually (gt_mem_nhds pd)] with t ht
    have q' := h.local_value (m.periodic (χrev χ)) (-t,q) ht
    simpa only [f,extend,CurvedFace.tube,CurvedFace.ray,neg_smul,smul_neg,neg_neg] using q'
  have w := e.eq_of_nhds
  simp only [zero_smul,add_zero,neg_zero,f,z.reversed.trace c p] at w
  refine ⟨w,?_⟩
  rw [e.deriv_eq,deriv_comp_neg,neg_zero,z.reversed.normal _,neg_zero]

theorem Cut.off (z : Cut χ d) (a : FaceMode → ℂ)
    (p : BoxPoint) (sp : d ≤ |p.1|) : collar χ a p = 0 := by
  simp [collar,z.outside _ sp]

theorem Zone.regularity (h : Zone i N d) (z : Cut χ d) (m : rapid a) :
    ContDiff ℝ ∞ (extend i d χ a) ∧ HasCompactSupport (extend i d χ a) ∧
    tsupport (extend i d χ a) ⊆ N := by
  have k := h.support (z.reversed.off a)
  have cp := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  exact ⟨h.regular (m.regular z.reversed) (m.periodic _) (z.reversed.off a),
    cp.of_isClosed_subset (isClosed_tsupport _) k,k.trans h.subset⟩

theorem Zone.estimate (h : Zone i N d) (z : Cut χ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : FaceMode → ℂ, rapid a →
      energy (extend i d χ a) ≤ C * halfCost a := by
  obtain ⟨A,pA,b⟩ := h.price
  obtain ⟨B,pB,v⟩ := z.reversed.total
  refine ⟨A*B,by positivity,?_⟩
  intro a m
  have c : ContDiff ℝ ∞ (pad (χrev χ) (raw a)) :=
    (z.reversed.regular.comp contDiff_fst).smul m.smooth
  have per := m.periodic (χrev χ)
  have van := z.reversed.off a
  rw [Cut.real_part] at van per
  rw [extend,Cut.real_part,mul_assoc]
  exact (b _ c per van).trans (mul_le_mul_of_nonneg_left (v a m d) pA)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
