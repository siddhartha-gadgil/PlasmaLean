/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest

/-! # Curl supported on a pair of pressure sheets -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

variable {P Q : Set Space} {Y₁ Y₂ Y₃ B A : Space → Space}

/-- Compact continuation of each side cancels inside the other regions. -/
theorem telescope (i : IsOpen P) (o : IsOpen Q) (nest : P ⊆ Q)
    (c₁ : ContDiff ℝ 1 Y₁) (c₂ : ContDiff ℝ 1 Y₂) (c₃ : ContDiff ℝ 1 Y₃)
    (ca : ContDiff ℝ 1 A) (ka : HasCompactSupport A)
    (eq : ∀ᵐ x, ∃ Y, B =ᶠ[𝓝 x] Y ∧ fieldCurl B x = 0 ∧
      (if x ∈ P then Y = Y₁ else if x ∈ Q then Y = Y₂ else Y = Y₃)) :
    (∫ x, ⟪B x,fieldCurl A x⟫) =
      (∫ x in Q, fieldDiv ((fun x => cross (A x) (Y₂ x)) - (fun x => cross (A x) (Y₃ x))) x) +
      (∫ x in P, fieldDiv ((fun x => cross (A x) (Y₁ x)) - (fun x => cross (A x) (Y₂ x))) x) := by
  let Z (Y : Space → Space) := fun x => cross (A x) (Y x)
  have smooth {Y} (c : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (Z Y) :=
    (crossBilinear.contDiff.comp ca).clm_apply c
  have k (Y) : HasCompactSupport (Z Y) := by
    apply ka.mono
    intro x hx z
    exact hx (by simp [Z,show A x = 0 from z,cross,crossProduct])
  have ik {Y : Space → Space} (c : ContDiff ℝ 1 Y) (h : HasCompactSupport Y) :
      Integrable (fieldDiv Y) :=
    integrable_fieldDiv c h.isCompact (fun _ j => image_eq_zero_of_notMem_tsupport j)
  have a := ik (smooth c₃) (k Y₃)
  have b := (ik ((smooth c₂).sub (smooth c₃)) ((k Y₂).sub (k Y₃))).indicator o.measurableSet
  have c := (ik ((smooth c₁).sub (smooth c₂)) ((k Y₁).sub (k Y₂))).indicator i.measurableSet
  rw [← integral_indicator i.measurableSet,← integral_indicator o.measurableSet,
    ← zero_add (∫ x, Q.indicator _ x),← integral_fieldDiv_eq_zero (smooth c₃) (k Y₃)]
  erw [← integral_add a b,← integral_add (a.add b) c]
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  obtain ⟨Y,e,z,r⟩ := hx
  have pair (cy : ContDiff ℝ 1 Y) : ⟪B x,fieldCurl A x⟫ = fieldDiv (Z Y) x := by
    have u : fieldCurl Y x = 0 := by rw [fieldCurl,← e.fderiv_eq]; exact z
    rw [curl_div_pair ca cy,u,inner_zero_left,sub_zero,e.self_of_nhds,real_inner_comm]
  have diff {X Y : Space → Space} (a : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y) :
      fieldDiv (fun z => Z X z - Z Y z) x = fieldDiv (Z X) x - fieldDiv (Z Y) x := by
    rw [fieldDiv,fieldDiv,fieldDiv,fderiv_fun_sub ((smooth a).differentiable one_ne_zero x)
      ((smooth b).differentiable one_ne_zero x),divOp_sub]
  rw [Pi.add_apply]
  by_cases hx : x ∈ P
  · rw [ite_eq_left hx] at r
    subst Y
    rw [indicator_of_mem hx,indicator_of_mem (nest hx),diff c₁ c₂,diff c₂ c₃,
      add_sub_cancel,add_sub_cancel,pair c₁]
  rw [indicator_of_notMem hx,add_zero]
  rw [ite_eq_right hx] at r
  by_cases hy : x ∈ Q
  · rw [ite_eq_left hy] at r
    subst Y
    rw [indicator_of_mem hy,diff c₂ c₃,add_sub_cancel,pair c₂]
  rw [ite_eq_right hy] at r
  subst Y
  rw [indicator_of_notMem hy,add_zero,pair c₃]

def surface (F J : Map3) (A : Space → Space) :=
  ∫ z, faceJac F z * ⟪J z,A (F z)⟫ ∂cellMeasure

def jump (Ψ : Space ≃ₜ Space) (i : CurvedFace) (X Y : Space → Space) (z : Plane) :=
  cross (movedNormal Ψ i z) (X (movedPoint Ψ i z) - Y (movedPoint Ψ i z))

theorem gauss_jump {Ψ : Space ≃ₜ Space} (r : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (c₁ : ContDiff ℝ 1 Y₁)
    (c₂ : ContDiff ℝ 1 Y₂) (ca : ContDiff ℝ 1 A) :
    (∫ x in Ψ '' core i.R i.z,
      fieldDiv ((fun x => cross (A x) (Y₁ x)) - (fun x => cross (A x) (Y₂ x))) x) =
      surface (movedPoint Ψ i) (jump Ψ i Y₁ Y₂) A := by
  rw [r.gauss i oi axis ci (show ContDiff ℝ 1 ((fun x => cross (A x) (Y₁ x)) -
    (fun x => cross (A x) (Y₂ x))) from
    ((crossBilinear.contDiff.comp ca).clm_apply c₁).sub
      ((crossBilinear.contDiff.comp ca).clm_apply c₂)),movedFlux,surface,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  rw [r.flux_eq,Pi.sub_apply,r.face_area]
  simp [jump,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem continuous_jump {Ψ : Space ≃ₜ Space} (r : RegularMove Ψ) (i : CurvedFace)
    (c₁ : ContDiff ℝ 1 Y₁) (c₂ : ContDiff ℝ 1 Y₂) :
    Continuous (jump Ψ i Y₁ Y₂) := by
  have f := (r.point_smooth i).continuous
  exact (crossBilinear.continuous.comp (r.normal_smooth i).continuous).clm_apply
    ((c₁.continuous.comp f).sub (c₂.continuous.comp f))

def Carries (B : Space → Space) (F G : Map3) :=
  ∃ J₁ J₂ : Map3, Continuous J₁ ∧ Continuous J₂ ∧
    ∀ A : Space → Space, ContDiff ℝ 1 A → HasCompactSupport A →
      (∫ x, ⟪B x,fieldCurl A x⟫) = surface G J₂ A + surface F J₁ A

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
