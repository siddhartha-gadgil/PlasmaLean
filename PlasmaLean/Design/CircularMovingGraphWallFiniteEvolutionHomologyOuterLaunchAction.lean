/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchResolvent

/-! # Representing the mixed stress by a smooth operator family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


variable {P : Plane → Space ≃ₜ Space}

section
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem quadratic_functional {u : Plane → E}
    {L : Plane → G →L[ℝ] E →L[ℝ] E}
    (hu : ContDiffAt ℝ 13 u 0) (hl : ContDiffAt ℝ 13 L 0) :
    ∃ F : Plane → G →L[ℝ] ℝ, ContDiffAt ℝ 13 F 0 ∧
      ∀ p g, F p g = ⟪L p g (u p),u p⟫ := by
  let η : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let ev : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  refine ⟨_,(η.contDiff.contDiffAt.comp _ hu).clm_comp
    ((ev.contDiff.contDiffAt.comp _ hu).clm_comp hl),?_⟩
  intro p g
  exact real_inner_comm (L p g (u p)) (u p)
end

open scoped UniformOperator BoundedContinuousFunction

theorem applyField_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → (Space →ᵇ (E →L[ℝ] E))} (h : ContDiffAt ℝ 13 F 0) :
    ContDiffAt ℝ 13 (fun p => applyFieldL (F p)) 0 :=
  (applyFieldL (E:=E) (G:=E)).contDiff.contDiffAt.comp _ h

theorem ChartFamily.tests (h : ChartFamily W P) (D : Set Space) :
    ∃ L : Plane → ShapeCoefficient →L[ℝ] Op D, ContDiffAt ℝ 13 L 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), ∀ Z : Space → Space, ∀ g : ShapeCoefficient,
        (∀ x, g x = fderiv ℝ Z x) → Acts D (stressMetric (fun _ => P p) Z 0) (L p g) := by
  obtain ⟨A,d,e⟩ := h.coefficients kernel (fun j i => kernel_regular j i)
  let J := applyFieldL (E:=Matrix) (G:=Matrix)
  have w : ContDiffAt ℝ 13 (fun p => J (A p)) 0 := applyField_regular d
  refine ⟨_,(contDiffAt_const (c:=Persist.multiplier D)).clm_comp w,?_⟩
  filter_upwards [e] with p hp Z g hg z
  filter_upwards [multiplier_apply (J (A p) g) z] with x hx
  change _ = A p x (g x) (z x) at hx
  refine hx.trans ?_
  rw [hp,hg,kernel_apply]
  rfl

/-- For all nearby charts the same bounded functional acts on every
test gradient. It does not require a regular choice of vacuum fields. -/
theorem ChartFamily.action (h : ChartFamily W P) (b : Side D B)
    (g : (side_mem b).toLp B ∈ (invisibleSpace D)ᗮ) :
    ∃ A : Plane → ShapeCoefficient →L[ℝ] ℝ, ContDiffAt ℝ 13 A 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), ∀ Z : Space → Space, ContDiff ℝ 2 Z →
        ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) →
        ∀ Y : Space → Space, Gap.Static D B (P p) Y →
          A p G = ∫ y in P p '' D, first (Z ∘ (P p).symm) Y 0 y := by
  obtain ⟨u,d,r⟩ := h.solution b g
  obtain ⟨L,w,c⟩ := h.tests D
  obtain ⟨A,z,f⟩ := quadratic_functional d w
  refine ⟨A,z,?_⟩
  filter_upwards [r,c] with p rp cp Z hZ G hG Y a
  obtain ⟨_,k⟩ := h.chart p
  obtain ⟨X,o,rfl⟩ := a.reference (R:=fun _ => P p) (t:=0) b k
  rw [f,rp _ o]
  exact quadratic_work b (h.regular p) hZ (cp Z G hG) k o

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
