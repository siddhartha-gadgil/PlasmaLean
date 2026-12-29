/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Coefficients

/-! # Real angular Fourier projections on the reference square -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f g : Label}
variable (S : Finset FaceMode) (a : FaceMode → ℂ)

def modes (S : Finset FaceMode) := S ∪ S.image Neg.neg

theorem subset_modes : S ⊆ modes S := Finset.subset_union_left

theorem modes_symm (k) (m : k ∈ modes S) : -k ∈ modes S := by
  rcases Finset.mem_union.mp m with h | h
  · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  simpa only [neg_neg] using subset_modes S hj

theorem modes_top : Tendsto modes atTop atTop :=
  tendsto_atTop_mono (fun s => subset_modes s) tendsto_id

def approx (f : Label) (S : Finset FaceMode) : Label :=
  fun q => (facePoly (modes S) (loadCoeff f) q).re

theorem smooth (f : Label) : ContDiff ℝ 1 (approx f S) :=
  facePoly_real_smooth _ _

theorem periodic (f : Label) : Periodic (approx f S) :=
  facePoly_real_periodic _ _

theorem approx_eq (f : Label) (q : Plane) :
    facePoly (modes S) (loadCoeff f) q = (approx f S q : ℂ) := by
  have h : conj (facePoly (modes S) (loadCoeff f) q) = facePoly (modes S) (loadCoeff f) q := by
    simpa only [facePoly,map_sum,map_mul,loadCoeff_neg,faceWave_neg] using
      sum_neg_modes (modes_symm S) (fun k => loadCoeff f k * faceWave k q)
  have b := congrArg Complex.im h
  rw [Complex.conj_im] at b
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

theorem approx_sub (h : Square f) (k : Square g) :
    approx (f-g) S = approx f S - approx g S := by
  funext q
  simp only [approx,facePoly,coeff_sub h k,sub_mul,Finset.sum_sub_distrib,Complex.sub_re,Pi.sub_apply]

theorem coeff_approx (f : Label) (k : FaceMode) :
    loadCoeff (approx f S) k = if k ∈ modes S then loadCoeff f k else 0 := by
  let w : FaceMode → Plane → ℂ := fun j q => loadCoeff f j * faceWave (j-k) q
  have c (j) : Continuous (w j) := continuous_const.mul (faceWave_diff _).continuous
  have e (q) : (approx f S q:ℂ) * conj (faceWave k q) = ∑ j ∈ modes S, w j q := by
    rw [← approx_eq,facePoly,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc,faceWave_sub]
  simp only [loadCoeff, e, faceMean_sum _ w c]
  simp [w,faceMean_mul,faceWave_mean,sub_eq_zero,loadCoeff]

theorem mass_approx (f : Label) :
    mass (approx f S) = (2*π)^2 * ∑ k ∈ modes S, ‖loadCoeff f k‖^2 := by
  have c := (smooth S f).continuous
  rw [mass,← cell_eq (v:= fun q => approx f S q ^ 2) (c.pow 2)]
  simpa only [approx_eq,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by norm_num : 2 ≠ 0),
    add_zero] using cell_face_parseval (modes S) (loadCoeff f)

theorem mass_error (h : Square f) :
    mass (approx f S - f) = mass f - mass (approx f S) := by
  have e := poly_pair (modes S) (loadCoeff f) h
  simp only [Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_re] at e
  rw [mass_sub (mem (smooth S f).continuous 2) h,show
      (∫ q, approx f S q * f q ∂cellMeasure) = mass (approx f S) from e.trans
        (mass_approx S f).symm]
  ring

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
