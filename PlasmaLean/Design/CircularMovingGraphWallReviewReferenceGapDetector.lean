/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapClock

/-! # Real closed tests for each complex Fourier coefficient -/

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
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

variable {i : CurvedFace} {N : Set Space} {l : ℝ}

theorem Collar.test (h : Collar i N) (k : FaceMode) (a : ℂ) (ha : a = 1 ∨ a = Complex.I) :
    ∃ T, ClosedTest N T ∧ ∀ q,
      ⟪i.Y (i.toTestFace.map q),T (i.toTestFace.map q)⟫ = (a * faceWave k q).re * i.speed q := by
  by_cases z : k = 0
  · subst k
    have w (q : Plane) : faceWave 0 q = 1 := by simp [faceWave,Newton.wave,phaseK]
    rcases ha with rfl | rfl
    · simpa only [w,one_mul,Complex.one_re] using h.clock
    · exact ⟨fun _ => 0,⟨univ,isOpen_univ,subset_univ _,contDiffOn_const,
        fun _ _ => by simp [curlOp]⟩,fun q => by simp [w]⟩
  let b := Complex.I * ((k.1:ℂ) * (i.ω:ℂ) + (k.2:ℂ))
  have nz : (k.1:ℝ) * i.ω + k.2 ≠ 0 := by
    intro eq
    by_cases u : k.1 = 0
    · rw [u,Int.cast_zero,zero_mul,zero_add] at eq
      exact z (Prod.ext u (Int.cast_eq_zero.mp eq))
    apply i.irr.ne_rational (-k.2) k.1
    rw [eq_div_iff (by exact_mod_cast u : (k.1:ℝ) ≠ 0),Int.cast_neg,mul_comm]
    linarith
  have bn : b ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast nz
  obtain ⟨ak,per,_⟩ := constant_wave k
  have c : ContDiff ℝ 2 (faceWave k) :=
    (ak.contDiff (n := 2)).comp (f := fun q : Plane => ((0:ℝ),q)) (by fun_prop)
  let L := Complex.reCLM.comp ((a/b) • ContinuousLinearMap.id ℝ ℂ)
  have desc : i.Descends (L ∘ faceWave k) := i.descends
    (fun x y => congrArg L (per.1 x y)) (fun x y => congrArg L (per.2 x y))
  obtain ⟨f,cf,ef⟩ := i.face_extension (L.contDiff.comp c) desc
  obtain ⟨cg,cl⟩ := gradient_test cf
  refine ⟨_root_.gradient f,⟨univ,isOpen_univ,subset_univ _,cg.contDiffOn,fun x _ => cl x⟩,?_⟩
  intro q
  have eq : f ∘ i.toTestFace.map = L ∘ faceWave k := funext ef
  have d := congrArg (fun g => fderiv ℝ g q) eq
  rw [fderiv_comp q (cf.differentiable (by norm_num) _) (show DifferentiableAt ℝ i.toTestFace.map q from
      (i.ak q trivial).differentiableAt),
    fderiv_comp q L.differentiableAt (c.differentiable (by norm_num) _),
    L.hasFDerivAt.fderiv] at d
  rw [real_inner_comm,inner_gradient_left,← i.vel q]
  refine (DFunLike.congr_fun d (i.speed q • (i.ω,1))).trans ?_
  rw [ContinuousLinearMap.comp_apply,map_smul,map_smul,smul_eq_mul,mul_comm]
  congr 1
  rw [faceWave_deriv]
  change ((a/b) * (Complex.I * ((k.1:ℂ) * ↑i.ω + (k.2:ℂ) * (↑(1:ℝ):ℂ)) *
    faceWave k q)).re = _
  rw [Complex.ofReal_one,mul_one,← mul_assoc,div_mul_cancel₀ _ bn]

theorem Collar.coefficient (h : Collar i N) (k : FaceMode) (a : ℂ)
    (ha : a = 1 ∨ a = Complex.I) (l : ℝ) :
    ∃ T, ClosedTest N T ∧ ∀ f : Label, Square f →
      facePair i.toTestFace.map (l • i.Y) f T =
        l * ((2*π)^2 * (a * conj (loadCoeff (weighted i f) k)).re) := by
  obtain ⟨T,t,w⟩ := h.test k a ha
  refine ⟨T,t,?_⟩
  intro f s
  have e := poly_pair {k} (fun _ => a) (weighted_square i s)
  simp only [facePoly,Finset.sum_singleton] at e
  rw [← e,facePair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.smul_apply,real_inner_smul_left,w,WallL2.weighted,WallL2.weight,CurvedFace.area]
  ring

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
