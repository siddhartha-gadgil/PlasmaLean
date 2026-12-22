/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFaceExtension
public import PlasmaLean.Design.CircularWallSmallAction

/-! # Closed tests for transport derivatives of Fourier modes -/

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

theorem CurvedFace.wave_form (i : CurvedFace) (k : FaceMode) :
    i.Detects (faceDir (fun q => i.speed q • (i.ω,1)) (faceWave k)) := by
  obtain ⟨a,per,_⟩ := constant_wave k
  have c : ContDiff ℝ 2 (faceWave k) :=
    (a.contDiff (n := 2)).comp (f := fun q : Plane => ((0:ℝ),q)) (by fun_prop)
  have scalar (L : ℂ →L[ℝ] ℝ) :
      ∃ A : Space → Space, ClosedTest (range i.toTestFace.map) A ∧
        ∀ q, inner ℝ (i.Y (i.toTestFace.map q)) (A (i.toTestFace.map q)) =
          L (fderiv ℝ (faceWave k) q (i.speed q • (i.ω,1))) := by
    have desc : i.Descends (L ∘ faceWave k) := i.descends
      (fun x y => congrArg L (per.1 x y)) (fun x y => congrArg L (per.2 x y))
    obtain ⟨f,cf,ef⟩ := i.face_extension (L.contDiff.comp c) desc
    obtain ⟨cg,z⟩ := gradient_test cf
    refine ⟨_root_.gradient f,⟨univ,isOpen_univ,subset_univ _,cg.contDiffOn,fun x _ => z x⟩,?_⟩
    intro q
    have eq : f ∘ i.toTestFace.map = L ∘ faceWave k := funext ef
    have d := congrArg (fun g => fderiv ℝ g q) eq
    rw [fderiv_comp q (cf.differentiable (by norm_num) _) (show DifferentiableAt ℝ i.toTestFace.map q from
        (i.ak q trivial).differentiableAt),
      fderiv_comp q L.differentiableAt (c.differentiable (by norm_num) _),
      L.hasFDerivAt.fderiv] at d
    rw [real_inner_comm,inner_gradient_left,← i.vel q]
    exact DFunLike.congr_fun d (i.speed q • (i.ω,1))
  obtain ⟨A,ca,ha⟩ := scalar Complex.reCLM
  obtain ⟨B,cb,hb⟩ := scalar Complex.imCLM
  refine ⟨A,B,ca,cb,?_⟩
  intro q
  rw [ha,hb]
  exact (Complex.re_add_im _).symm

end Persist

end PlasmaLean.Circular.Construction.Flow
