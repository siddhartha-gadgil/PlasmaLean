/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorOrbit

/-! # Gradient covariance for a change of angular chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {K B J Y : Map3} {ψ : Label}

/-- The forward chart sends physical angles to predicted exterior angles.
Only differentiability of the immersion in the new variables is used. -/
structure Chart (K B J Y : Map3) (ψ : Label) : Prop where
  analytic : AnalyticOnNhd ℝ ψ univ
  ax : ∀ v w, ψ (v+2*π,w) = ψ (v,w)+2*π
  au : ∀ v w, ψ (v,w+2*π) = ψ (v,w)
  positive : ∀ z, 0 < fderiv ℝ ψ z (1,0)
  diff : Differentiable ℝ J
  imm : ∀ z, Function.Injective (fderiv ℝ J z)
  image : J ∘ relabel ψ = K
  field : Y ∘ relabel ψ = B

namespace Chart
variable (h : Chart K B J Y ψ)
include h

theorem rel (z : Plane) : AnalyticAt ℝ (relabel ψ) z :=
  (h.analytic z trivial).prod analyticAt_snd

theorem clock (z v : Plane) :
    (fderiv ℝ (relabel ψ) z v).2 = v.2 := by
  have d : HasFDerivAt (relabel ψ)
      ((fderiv ℝ ψ z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (h.analytic z trivial).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [d.fderiv]
  rfl

theorem onto (z : Plane) : Function.Surjective (fderiv ℝ (relabel ψ) z) := by
  have d : HasFDerivAt (relabel ψ)
      ((fderiv ℝ ψ z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (h.analytic z trivial).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ (relabel ψ) z).toLinearMap)).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨v,w⟩ e
  have hw : w = 0 := (h.clock z (v,w)).symm.trans (congrArg Prod.snd e)
  subst w
  change fderiv ℝ (relabel ψ) z (v,0) = 0 at e
  rw [d.fderiv] at e
  have eq : fderiv ℝ ψ z (v,0) = 0 := congrArg Prod.fst e
  rw [show (v,(0:ℝ)) = v • ((1,0):Plane) by simp,map_smul,smul_eq_mul] at eq
  rw [(mul_eq_zero.mp eq).resolve_right (h.positive z).ne']
  rfl

theorem derivative (z v : Plane) :
    fderiv ℝ K z v = fderiv ℝ J (relabel ψ z) (fderiv ℝ (relabel ψ) z v) := by
  rw [← h.image,fderiv_comp z (h.diff _) (h.rel z).differentiableAt]
  rfl

theorem gradient (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    {F : Label} (af : AnalyticOnNhd ℝ F univ) (z : Plane) :
    surfaceGrad K (F ∘ relabel ψ) z = surfaceGrad J F (relabel ψ z) := by
  obtain ⟨⟨v,hv⟩,a⟩ := surfaceGrad_spec (F := F ∘ relabel ψ) (imm z)
  obtain ⟨⟨u,hu⟩,b⟩ := surfaceGrad_spec (F := F) (h.imm (relabel ψ z))
  obtain ⟨w,hw⟩ := h.onto z u
  have ew : fderiv ℝ K z w = surfaceGrad J F (relabel ψ z) := by
    rw [h.derivative,hw,hu]
  have orth : ⟪surfaceGrad K (F ∘ relabel ψ) z - surfaceGrad J F (relabel ψ z),
      fderiv ℝ K z (v-w)⟫ = 0 := by
    rw [inner_sub_left,a,h.derivative,b,fderiv_comp z (af _ trivial).differentiableAt
      (h.rel z).differentiableAt,ContinuousLinearMap.comp_apply,sub_self]
  rw [map_sub,hv,ew] at orth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp orth)

end Chart


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
