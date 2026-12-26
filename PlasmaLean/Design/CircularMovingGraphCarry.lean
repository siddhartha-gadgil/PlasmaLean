/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphContinued
public import PlasmaLean.Design.CircularMovingGraphExteriorHarmonic
public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Transport of a reference potential without harmonic continuation -/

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

open Metric


variable {Ψ : Space ≃ₜ Space}




theorem RegularMove.carry (h : RegularMove Ψ) (a : HarmonicSide U) :
    ContDiff ℝ 1 (transported Ψ a.Y) ∧
    ∀ y ∈ Ψ '' U, ∀ v, fderiv ℝ (a.u ∘ Ψ.symm) y v = ⟪transported Ψ a.Y y,v⟫ := by
  have eq : transported Ψ a.Y = covector Ψ.symm a.Y := by
    funext y
    rw [transported,← h.deriv_symm]
    rfl
  rw [eq]
  refine ⟨covector_smooth (n := 1) (h.backward.of_le (by norm_num)) a.cy,?_⟩
  rintro _ ⟨x,hx,rfl⟩ v
  rw [fderiv_comp _ (a.cu.differentiable one_ne_zero _)
    (h.backward.differentiable (by norm_num) _),ContinuousLinearMap.comp_apply,
    covector,ContinuousLinearMap.adjoint_inner_left,Ψ.symm_apply_apply,a.grad x hx]

theorem RegularMove.carry_integrable (h : RegularMove Ψ) (a : HarmonicSide U)
    (ma : MemLp a.Y 2 (volume.restrict U)) (cp : IsCompact L)
    (fix : ∀ x, x ∉ L → Ψ x = x) :
    MemLp (transported Ψ a.Y) 2 (volume.restrict (Ψ '' U)) := by
  have c := (h.carry a).1.continuous
  have near := (c.norm.pow 2).continuousOn.integrableOn_compact (μ := volume) cp
  have far : (Ψ '' U) ∩ Lᶜ ⊆ U := by
    rintro y ⟨⟨x,hx,e⟩,m⟩
    exact (Ψ.injective (e.trans (fix y m).symm)) ▸ hx
  have b := ma.mono_measure (Measure.restrict_mono far le_rfl)
  have ae : a.Y =ᵐ[volume.restrict ((Ψ '' U) ∩ Lᶜ)] transported Ψ a.Y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (ae_restrict_mem cp.measurableSet.compl)] with x hx
    exact (h.transport_off cp fix _ _ hx).symm
  rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
  have i := (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mp (b.ae_eq ae)
  exact (near.union i).mono_set (fun x m => or_iff_not_imp_left.mpr fun l => ⟨m,l⟩)

theorem far_decay {C : Set Space} (co : IsCompact C) (sub : Cᶜ ⊆ U) (inc : L ⊆ C)
    (cp : IsCompact L) (fix : ∀ t y, y ∉ L → D t y = 0)
    {t : X} {v : gradientSpace U} (sol : WeakCorrection D U B t v)
    (h : RegularMove Ψ) (mov : ∀ y, Ψ y = y + D t y) {I W : Space → Space}
    (cw : Continuous W)
    (eq : (fun x => transported Ψ (I + v.val) x - I x) =ᵐ[volume.restrict (Ψ '' U)] W)
    {u : Space → ℝ} (du : ∀ y ∈ Ψ '' U, HasFDerivAt u (innerSL ℝ (W y)) y) :
    ∃ a, Tendsto u (cocompact Space) (𝓝 a) := by
  obtain ⟨w,e,d⟩ := far_field D sub (compl_subset_compl.mpr inc) cp fix sol
  have f (x) (m : x ∉ L) : Ψ x = x := by rw [mov,fix t x m,add_zero]
  have far : Cᶜ ⊆ Ψ '' U :=
    fun y m => ⟨y,sub m,f y (mt (@inc y) m)⟩
  have ae : W =ᵐ[volume.restrict Cᶜ] w.val := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset far eq,e,
      ae_restrict_mem co.measurableSet.compl] with y a b m
    rw [← a,b,h.transport_off cp f _ y (mt (@inc y) m),Pi.add_apply,add_sub_cancel_left]
  obtain ⟨R,pR,bnd⟩ := co.isBounded.subset_ball_lt 0 0
  have out : {x : Space | R < ‖x‖} ⊆ Cᶜ := by
    intro x hx m
    exact (not_lt.mpr (le_of_lt (show R < ‖x‖ from hx))) (by simpa [mem_ball] using bnd m)
  exact exterior_limit co.measurableSet.compl w d cw ae pR out
    (fun y hy => du y (far (out hy)))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
