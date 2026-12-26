/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTransportGradient
public import PlasmaLean.Design.CircularMovingGraphHarmonicSides
public import PlasmaLean.Design.CircularMovingGraphSidePatch

/-! # Exact harmonic corrections on the moved exterior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

open Metric
variable {W : Space → Space}

/-- Extend the primitive through the reference interface and compose back to
the physical exterior. -/
theorem RegularMove.exterior_primitive (h : RegularMove Ψ) (o : CurvedFace)
    (oo : o.Outward (core o.R o.z)) (w : gradientSpace (Ψ '' (core o.R o.z)ᶜ))
    (cw : ContDiff ℝ 1 W) (eq : w.val =ᵐ[volume.restrict (Ψ '' (core o.R o.z)ᶜ)] W) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ ∀ y ∈ Ψ '' (core o.R o.z)ᶜ,
      HasFDerivAt f (innerSL ℝ (W y)) y := by
  let D := (core o.R o.z)ᶜ
  have e : w.val =ᵐ[volume.restrict (interior (Ψ '' D))] W :=
    eq.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl))
  obtain ⟨u,du⟩ := gradient_potential isOpen_interior interior_subset cw.continuous.continuousOn e
  have cv : ContDiff ℝ 1 (covector Ψ W) :=
    covector_smooth (n := 1) (h.smooth.of_le (by norm_num)) cw
  have dv (x) (m : x ∈ interior D) :
      HasFDerivAt (u ∘ Ψ) (innerSL ℝ (covector Ψ W x)) x := by
    have p : Ψ x ∈ interior (Ψ '' D) := by
      rw [← Ψ.image_interior]
      exact mem_image_of_mem _ m
    convert (du _ p).comp x (h.smooth.differentiable (by norm_num) x).hasFDerivAt using 1
    ext v
    rw [covector,innerSL_apply_apply,ContinuousLinearMap.adjoint_inner_left]
    rfl
  obtain ⟨g,cg,_,dg⟩ := glue_primitive isOpen_interior dv cv.continuous
    (exterior_patch o oo cv _ dv)
  rw [show closure (interior D) = D from exterior_closed o oo] at dg
  refine ⟨g ∘ Ψ.symm,cg.comp (h.backward.of_le (by norm_num)),?_⟩
  rintro _ ⟨x,m,rfl⟩
  have b := (dg (Ψ.symm (Ψ x)) (by rwa [Ψ.symm_apply_apply])).comp (Ψ x)
    (h.backward.differentiable (by norm_num) (Ψ x)).hasFDerivAt
  convert b using 1
  ext v
  rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,innerSL_apply_apply,
    covector,ContinuousLinearMap.adjoint_inner_left,h.deriv_symm,Ψ.symm_apply_apply,
    (h.invert x).self_apply_inverse]

theorem classical_weak_div (w : gradientSpace U) (cw : ContDiff ℝ 1 W)
    (eq : w.val =ᵐ[volume.restrict U] W) (reg : U ⊆ closure (interior U))
    (div : ∀ x ∈ interior U, fieldDiv W x = 0) :
    WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) w := by
  have z : EqOn (fieldDiv W) 0 U :=
    (show EqOn (fieldDiv W) 0 (interior U) from div).closure
      (continuous_fieldDiv cw) continuous_const |>.mono reg
  intro φ c k sub
  let A := fun x => φ x • W x
  have ca : ContDiff ℝ 1 A := (c.of_le (by norm_num) : ContDiff ℝ 1 φ).smul cw
  have off (x) (n : x ∉ tsupport φ) : A x = 0 := by
    simp [A,image_eq_zero_of_notMem_tsupport n]
  simp only [mul_zero,integral_zero,neg_zero,ContinuousLinearMap.id_apply]
  rw [← integral_fieldDiv_eq_zero ca (hasCompactSupport_of_vanish k.isCompact off),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun x hx => fieldDiv_vanish (isClosed_tsupport φ) off x (mt (@sub x) hx))]
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [hx,inner_gradient_left,show fieldDiv A x = _ from
    fieldDiv_smul (c.differentiable (by norm_num) x) (cw.differentiable one_ne_zero x)]
  have a : φ x * fieldDiv W x = 0 := by
    by_cases m : x ∈ tsupport φ
    · exact mul_eq_zero_of_right _ (z (sub m))
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport m) _
  rw [a,add_zero]
  rfl

/-- A finite-energy classical exterior gradient admits a normalization
of its primitive at infinity, giving the harmonic side used by the trace problem. -/
theorem RegularMove.exterior_harmonic (h : RegularMove Ψ) (o : CurvedFace)
    (oo : o.Outward (core o.R o.z)) (co : IsCompact (closure (core o.R o.z)))
    (w : gradientSpace (Ψ '' (core o.R o.z)ᶜ))
    (cw : ContDiff ℝ 1 W) (eq : w.val =ᵐ[volume.restrict (Ψ '' (core o.R o.z)ᶜ)] W)
    (div : ∀ y ∈ interior (Ψ '' (core o.R o.z)ᶜ), fieldDiv W y = 0) :
    ∃ g : HarmonicSide (Ψ '' (core o.R o.z)ᶜ), g.Y = W ∧
      MemLp g.Y 2 (volume.restrict (Ψ '' (core o.R o.z)ᶜ)) := by
  let S := Ψ '' (core o.R o.z)ᶜ
  have mu : MeasurableSet S :=
    Ψ.measurableEmbedding.measurableSet_image' (show IsOpen (core o.R o.z) from
      o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _).measurableSet.compl
  have reg : closure (interior S) = S := by
    unfold S
    rw [← Ψ.image_interior,← Ψ.image_closure,exterior_closed o oo]
  have weak := classical_weak_div w cw eq reg.ge div
  have z := rep_div weak cw eq
  rw [reg] at z
  obtain ⟨u,cu,du⟩ := h.exterior_primitive o oo w cw eq
  obtain ⟨R,pR,bnd⟩ := (co.image Ψ.continuous).isBounded.subset_ball_lt 0 0
  have far : {x : Space | R < ‖x‖} ⊆ S := by
    intro x hx
    refine ⟨Ψ.symm x,fun m => ?_,Ψ.apply_symm_apply x⟩
    have t := bnd (mem_image_of_mem (⇑Ψ) (subset_closure m))
    exact (not_lt.mpr (le_of_lt (show R < ‖x‖ from hx))) (by simpa [mem_ball] using t)
  obtain ⟨a,lim⟩ := exterior_limit mu w weak cw.continuous eq.symm pR far
    (fun y hy => du y (far hy))
  refine ⟨⟨fun y => u y - a,W,cu.sub contDiff_const,cw,by simpa using lim.sub_const a,
    ?_,fun y m => z m⟩,rfl,(Lp.memLp w.val).ae_eq eq⟩
  intro y m v
  rw [((du y m).sub_const a).fderiv]
  rfl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
