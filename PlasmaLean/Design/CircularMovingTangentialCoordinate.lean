/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialTrace
public import PlasmaLean.Design.CircularMovingGraphRegularityPull
public import PlasmaLean.Design.CircularMovingShiftWork

/-! # Angular coordinate traces and their exact rotation law -/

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

namespace Frequency

variable {i j : CurvedFace} {U : Set Space} {B : Space → Space}

/-- Pullback of a classical gradient evaluated on a coordinate direction. -/
def coordinate (i : CurvedFace) (e : Plane) (u : potentials) (q : Plane) :=
  fderiv ℝ (u.val ∘ i.toTestFace.map) q e

theorem coordinate_trace (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) (e : Plane) :
    Nonempty (TangentialTrace U (coordinate i e)) := by
  let C := fun q => (i.area q)⁻¹ • fderiv ℝ i.toTestFace.map q e
  let B := C ∘ Function.invFun i.toTestFace.map
  have eq : B ∘ i.toTestFace.map = C := by
    funext q
    have h := Function.invFun_eq (f := i.toTestFace.map) (mem_range_self q)
    obtain ⟨m,n,he⟩ := i.emb.injective _ _ h.symm
    have r (p) : i.toTestFace.map (p+(2*π*m,2*π*n)) = i.toTestFace.map p :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ p m n
    change C (Function.invFun i.toTestFace.map (i.toTestFace.map q)) = C q
    rw [he]
    unfold C CurvedFace.area
    rw [jac_per r,← fderiv_comp_add_right,funext r]
  have cb : ContDiff ℝ 2 (B ∘ i.toTestFace.map) := by
    rw [eq]
    exact i.inv_area_smooth.smul (i.ak.fderiv.contDiff.clm_apply contDiff_const)
  have tan (q) : ⟪B (i.toTestFace.map q),i.N q⟫ = 0 := by
    rw [show B (i.toTestFace.map q) = C q from congrFun eq q]
    simp [C,real_inner_smul_left,i.normal]
  have r : (fun (u : potentials) q => i.area q *
      ⟪gradient u.val (i.toTestFace.map q),B (i.toTestFace.map q)⟫) = coordinate i e := by
    funext u q
    have pos : 0 < i.area q := jac_positive i.toClockFace q
    rw [show B (i.toTestFace.map q) = C q from congrFun eq q]
    simp only [C,map_smul,smul_eq_mul,inner_gradient_left,coordinate,
      fderiv_comp q ((test_regularity u).1.differentiable (by norm_num) _)
        (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt),
      ContinuousLinearMap.comp_apply]
    field_simp
  rw [← r]
  exact trace_of_cross weak off cb tan

private theorem coordinate_cont (i : CurvedFace) (e : Plane) (u : potentials) :
    Continuous (coordinate i e u) :=
  (((test_regularity u).1.comp i.ak.contDiff).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

private theorem coordinate_per (i : CurvedFace) (e : Plane) (u : potentials) :
    Periodic (coordinate i e u) := by
  have per (d : Plane) (h : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
      (q : Plane) : coordinate i e u (q+d) = coordinate i e u q := by
    have he : (fun p => (u.val ∘ i.toTestFace.map) (p+d)) = u.val ∘ i.toTestFace.map :=
      funext fun p => congrArg u.val (h p)
    rw [coordinate,coordinate,← fderiv_comp_add_right,he]
  constructor
  · intro x y
    simpa using per _ i.emb.periodicTorus.torusMap_add_θ (x,y)
  · intro x y
    simpa using per _ i.emb.periodicTorus.torusMap_add_φ (x,y)

private def waveTest (k : FaceMode) (q : Plane) := (faceWave k q).re - (faceWave k q).im

private theorem waveTest_per (k : FaceMode) : Periodic (waveTest k) := by
  constructor <;> intro a b <;> simp [waveTest,faceWave,embedPoint,wave_a,wave_u]

private theorem waveTest_load (k : FaceMode) {y : Label} (cy : Continuous y) :
    (∫ q, waveTest k q * y q ∂cellMeasure) = realLoad y k := by
  obtain ⟨n,hn⟩ := mem_square k
  have h := realLoad_cell (square_symm n) (Pi.single k 1) cy
  have e : realPoly (square n) (Pi.single k 1) = waveTest k := by
    funext q
    rw [realPoly_signed (square_symm n),Finset.sum_eq_single_of_mem k hn]
    · simp [waveTest]
    intro l _ ne
    simp [ne]
  have cw : Continuous (waveTest k) := (Complex.continuous_re.comp (faceWave_diff k).continuous).sub (Complex.continuous_im.comp (faceWave_diff k).continuous)
  erw [e,cell_eq (cw.mul cy),Finset.sum_eq_single_of_mem k hn] at h
  · simpa using h
  intro l _ ne
  simp [ne]

/-- Signed real Fourier coefficients rotate by the opposite phase under
translation of the test function's argument. -/
theorem realLoad_shift (k : FaceMode) {y : Label} (cy : Continuous y) (py : Periodic y)
    (d : Plane) (t : ℝ) :
    realLoad (fun q => y (q+t • d)) k =
      cos (angularRate k d*t) * realLoad y k + sin (angularRate k d*t) * realLoad y (-k) := by
  have cw (l : FaceMode) : Continuous (waveTest l) :=
    (Complex.continuous_re.comp (faceWave_diff l).continuous).sub (Complex.continuous_im.comp (faceWave_diff l).continuous)
  have c : Continuous (fun q => waveTest k q * y (q+t • d)) :=
    (cw k).mul (cy.comp (continuous_id.add continuous_const))
  have p : Periodic (fun q => waveTest k q * y (q+t • d)) := by
    obtain ⟨a,b⟩ := d
    constructor <;> intro x y <;>
      simp [Prod.smul_mk,Prod.mk_add_mk,(waveTest_per k).first,(waveTest_per k).second,
        add_right_comm _ (2*π),py.first,py.second]
  rw [← waveTest_load k (show Continuous (fun q => y (q+t • d)) from cy.comp (continuous_id.add continuous_const)),← cell_eq c,
    ← AmbientShift.cell_shift p ((-t) • d)]
  erw [cell_eq (show Continuous (fun q => waveTest k (q+(-t) • d) * y (q+(-t) • d+t • d)) from
    c.comp (continuous_id.add continuous_const)),← waveTest_load k cy,← waveTest_load (-k) cy,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((cell_integrable ((cw k).mul cy)).const_mul _)
      ((cell_integrable ((cw (-k)).mul cy)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [waveTest,Pi.mul_apply]
  rw [signed_translate,add_assoc q,neg_smul,neg_add_cancel,add_zero,mul_neg,cos_neg,sin_neg]
  ring

open AmbientShift

/-- The rotation law extends by density to the completed space of gradients. -/
theorem TangentialTrace.translate {d e : Plane} {P : AmbientShift}
    (T : TangentialTrace U (coordinate i e)) (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U) (sh : P.Translates i d)
    (v : gradientSpace U) (k : FaceMode) (t : ℝ) :
    T.coeff k (P.pullGradient U t v) = cos (angularRate k d*t) * T.coeff k v +
      sin (angularRate k d*t) * T.coeff (-k) v := by
  apply (testMap_dense U).induction_on (p := fun w =>
    T.coeff k (P.pullGradient U t w) = cos (angularRate k d*t) * T.coeff k w +
      sin (angularRate k d*t) * T.coeff (-k) w) v
  · apply isClosed_eq <;> fun_prop
  intro u
  have a : coordinate i e (P.pullTest t u) = fun q => coordinate i e u (q+t • d) := by
    have h : (P.pullTest t u).val ∘ i.toTestFace.map =
        fun q => (u.val ∘ i.toTestFace.map) (q+t • d) := funext fun q => congrArg u.val (sh t q)
    funext q
    rw [coordinate,coordinate,h,fderiv_comp_add_right]
  rw [P.pullGradient_test mu inv,T.test,T.test,T.test,a]
  exact realLoad_shift k (coordinate_cont i e u) (coordinate_per i e u) d t

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
