/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJoin
public import PlasmaLean.Design.CircularMovingGraphExteriorHarmonic
public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Global realization of the exterior correction from a local vacuum field -/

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

theorem RegularMove.transport_off (h : RegularMove Ψ) (cp : IsCompact L)
    (fix : ∀ x, x ∉ L → Ψ x = x) (Y : Space → Space) (x : Space) (m : x ∉ L) :
    transported Ψ Y x = Y x := by
  have off (y) (hy : y ∉ L) : Ψ.symm y = y := Ψ.symm_apply_eq.mpr (fix y hy).symm
  have g : (⇑Ψ.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds (show x ∈ Lᶜ from m)] with y hy
    exact off y hy
  rw [transported,← h.deriv_symm,g.fderiv_eq,off x m,fderiv_id]
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem global_correction (h : RegularMove Ψ) (cp : IsCompact L)
    (fix : ∀ t y, y ∉ L → D t y = 0) {t : X} (mov : ∀ y, Ψ y = y + D t y)
    {v : gradientSpace U} (sol : WeakCorrection D U B t v)
    {S C : Set Space} (co : IsCompact C) (inc : L ⊆ C) (sub : Cᶜ ⊆ U)
    (win : C ⊆ interior S) {R : Space → Space}
    (r : PhysicalRegion (Ψ '' U) S (transported Ψ (B + v.val)) R)
    (cb : ContDiffOn ℝ 1 B (interior S))
    (db : ∀ x ∈ interior (Ψ '' U) ∩ interior S, fieldDiv B x = 0) :
    ∃ W : Space → Space, ContDiff ℝ 1 W ∧
      ((fun x => transported Ψ (B + v.val) x - B x) =ᵐ[volume.restrict (Ψ '' U)] W) ∧
      (∀ y ∈ interior (Ψ '' U), fieldDiv W y = 0) ∧ EqOn W (R - B) (interior S) := by
  obtain ⟨δ,p,a⟩ := co.exists_cthickening_subset_open isOpen_interior win
  obtain ⟨Q,q,b,e⟩ := far_recovery D co sub inc cp fix sol p
  have f (x) (m : x ∉ L) : Ψ x = x := by rw [mov,fix t x m,add_zero]
  have out : (cthickening δ C)ᶜ ⊆ Cᶜ := compl_subset_compl.mpr (self_subset_cthickening C)
  have outside : (cthickening δ C)ᶜ ⊆ Lᶜ := out.trans (compl_subset_compl.mpr inc)
  refine join_representatives (U := Ψ '' U) (E := (cthickening δ C)ᶜ) isOpen_interior isClosed_cthickening.isOpen_compl
    (fun y => or_iff_not_imp_right.mpr fun m => a (not_not.mp m))
    (fun x m => ⟨x,sub (out m),f x (outside m)⟩)
    ((r.regular.of_le (by norm_num) : ContDiff ℝ 1 R).contDiffOn.sub cb) q ?_ ?_ ?_ e
  · filter_upwards [r.agrees] with x hx m
    rw [Pi.sub_apply,hx (interior_subset m)]
  · filter_upwards [b,ae_restrict_mem isClosed_cthickening.measurableSet.compl] with x hx m
    rw [hx,h.transport_off cp f _ x (outside m),Pi.add_apply,add_sub_cancel_left]
  · intro x m
    rw [fieldDiv,fderiv_sub (r.regular.differentiable (by norm_num) x)
      ((cb.contDiffAt (isOpen_interior.mem_nhds m.2)).differentiableAt one_ne_zero),
      divOp_sub,← fieldDiv,← fieldDiv,r.vacuum.div_eq_zero x m,db x m,sub_zero]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
