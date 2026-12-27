/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineMagnetic
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffBound

/-! # The weak directional derivative across nested pressure sheets -/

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
open MaxwellGroup.Kirchhoff

variable {P Q : Set Space} {Y₁ Y₂ Y₃ B A : Space → Space}

def directional (B A : Space → Space) (v : Space) (x : Space) :=
  ⟪B x,fderiv ℝ A x v⟫ + ⟪fderiv ℝ B x v,A x⟫

def flowProbe (B A : Space → Space) (v : Space) (x : Space) :=
  ⟪B x,A x⟫ • v

theorem flowProbe_div (cb : ContDiff ℝ 1 B) (ca : ContDiff ℝ 1 A) (v x : Space) :
    fieldDiv (flowProbe B A v) x = directional B A v x := by
  have b := cb.differentiable one_ne_zero x
  have a := ca.differentiable one_ne_zero x
  change fieldDiv (fun y => ⟪B y,A y⟫ • (fun _ : Space => v) y) x = _
  rw [fieldDiv_smul (b.inner ℝ a) (differentiableAt_const _),QSRank.along,
    fderiv_inner_apply ℝ b a,fieldDiv]
  simp [divOp,directional]

theorem flowProbe_smooth (cb : ContDiff ℝ 1 B) (ca : ContDiff ℝ 1 A) (v : Space) :
    ContDiff ℝ 1 (flowProbe B A v) := (cb.inner ℝ ca).smul contDiff_const

/-- Reconstructing the divergence from the three smooth sides yields an integrable
bulk term, even though the distributional derivative itself has a surface part. -/
theorem directional_telescope (i : IsOpen P) (o : IsOpen Q) (nest : P ⊆ Q)
    (c₁ : ContDiff ℝ 1 Y₁) (c₂ : ContDiff ℝ 1 Y₂) (c₃ : ContDiff ℝ 1 Y₃)
    (ca : ContDiff ℝ 1 A) (ka : HasCompactSupport A) (v : Space)
    (eq : ∀ᵐ x, ∃ Y, B =ᶠ[𝓝 x] Y ∧
      (if x ∈ P then Y = Y₁ else if x ∈ Q then Y = Y₂ else Y = Y₃)) :
    Integrable (directional B A v) ∧
    (∫ x, directional B A v x) =
      (∫ x in Q, fieldDiv (flowProbe Y₂ A v - flowProbe Y₃ A v) x) +
      (∫ x in P, fieldDiv (flowProbe Y₁ A v - flowProbe Y₂ A v) x) := by
  let Z (Y : Space → Space) := flowProbe Y A v
  have smooth {Y} (c : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (Z Y) := flowProbe_smooth c ca v
  have k (Y) : HasCompactSupport (Z Y) := by
    apply ka.mono
    intro x hx z
    exact hx (by simp [Z,flowProbe,show A x = 0 from z])
  have ik {Y : Space → Space} (c : ContDiff ℝ 1 Y) (h : HasCompactSupport Y) :
      Integrable (fieldDiv Y) :=
    integrable_fieldDiv c h.isCompact (fun _ j => image_eq_zero_of_notMem_tsupport j)
  have a := ik (smooth c₃) (k Y₃)
  have b := (ik ((smooth c₂).sub (smooth c₃)) ((k Y₂).sub (k Y₃))).indicator o.measurableSet
  have c := (ik ((smooth c₁).sub (smooth c₂)) ((k Y₁).sub (k Y₂))).indicator i.measurableSet
  have h : directional B A v =ᵐ[volume] fieldDiv (Z Y₃) +
      Q.indicator (fieldDiv (Z Y₂ - Z Y₃)) + P.indicator (fieldDiv (Z Y₁ - Z Y₂)) := by
    filter_upwards [eq] with x hx
    obtain ⟨Y,e,r⟩ := hx
    have pair (cy : ContDiff ℝ 1 Y) : directional B A v x = fieldDiv (Z Y) x := by
      rw [show Z Y = _ from rfl, flowProbe_div cy ca]
      unfold directional
      rw [e.self_of_nhds,e.fderiv_eq]
    have diff {X Y : Space → Space} (a : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y) :
        fieldDiv (Z X - Z Y) x = fieldDiv (Z X) x - fieldDiv (Z Y) x := by
      rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub ((smooth a).differentiable one_ne_zero x)
        ((smooth b).differentiable one_ne_zero x),divOp_sub]
    rw [Pi.add_apply,Pi.add_apply]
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
  refine ⟨((a.add b).add c).congr h.symm,?_⟩
  rw [integral_congr_ae h]
  erw [integral_add' (a.add b) c,integral_add' a b,
    integral_fieldDiv_eq_zero (smooth c₃) (k Y₃),zero_add,
    integral_indicator o.measurableSet,integral_indicator i.measurableSet]
  rfl

def directionalJump (Ψ : Space ≃ₜ Space) (i : CurvedFace)
    (X Y : Space → Space) (θ : Ray) (q : Plane) :=
  (-⟪(θ:Space),movedNormal Ψ i q⟫) • (X (movedPoint Ψ i q) - Y (movedPoint Ψ i q))

theorem directional_gauss {Ψ : Space ≃ₜ Space} (r : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (c₁ : ContDiff ℝ 1 Y₁)
    (c₂ : ContDiff ℝ 1 Y₂) (ca : ContDiff ℝ 1 A) (θ : Ray) :
    (∫ x in Ψ '' core i.R i.z,
      fieldDiv (flowProbe Y₁ A θ - flowProbe Y₂ A θ) x) =
      surface (movedPoint Ψ i) (directionalJump Ψ i Y₁ Y₂ θ) A := by
  have c : ContDiff ℝ 1 (flowProbe Y₁ A θ - flowProbe Y₂ A θ) :=
    (flowProbe_smooth c₁ ca θ).sub (flowProbe_smooth c₂ ca θ)
  rw [r.gauss i oi axis ci c,movedFlux,surface,← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  rw [r.flux_eq,Pi.sub_apply,r.face_area]
  simp only [directionalJump,flowProbe,inner_sub_left,real_inner_smul_left]
  ring

theorem directional_cap {Ψ : Space ≃ₜ Space} (r : RegularMove Ψ) (i : CurvedFace)
    (c₁ : ContDiff ℝ 1 Y₁) (c₂ : ContDiff ℝ 1 Y₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖directionalJump Ψ i Y₁ Y₂ θ q‖ ≤ M := by
  have f := (r.point_smooth i).continuous
  obtain ⟨M,p,b⟩ := cap ((c₁.continuous.comp f).sub (c₂.continuous.comp f))
  refine ⟨M,p,fun θ => ?_⟩
  filter_upwards [b] with q h
  rw [directionalJump,norm_smul,norm_neg]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans (by rw [r.normal_unit]; simp))).trans h

def Gradients (B : Space → Space) (F G : Map3) (J N : Ray → Map3) :=
  ∀ θ : Ray, ∀ A : Space → Space, ContDiff ℝ 1 A → HasCompactSupport A →
    Integrable (directional B A θ) ∧
    (∫ x, directional B A θ x) = surface G (N θ) A + surface F (J θ) A

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
