/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackClassical
public import PlasmaLean.Design.CircularMovingGraphPrimitive

/-! # A compact primitive of the change of an incident field under graph transport -/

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
variable {H W : Space → Space} {C Ω : Set Space}
theorem primitiveSegment_regular_two (c : ContDiff ℝ 2 W) :
    ContDiff ℝ 2 (primitiveSegment W) := by
  let f := fun (p : Space × Space) (t : ℝ) => ⟪W (p.1 + t • (p.2-p.1)),p.2-p.1⟫
  have cf : ContDiff ℝ (2 : ℕ∞) (Function.uncurry f) := by
    unfold f Function.uncurry
    norm_num
    apply ContDiff.inner ℝ <;> fun_prop
  unfold primitiveSegment
  simpa using! ContDiff.parametric_integral (μ := volume)
    isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top (a := (0:ℝ)) (b := 1)).ne cf


theorem RegularMove.deriv_symm (h : RegularMove Ψ) (y : Space) :
    fderiv ℝ Ψ.symm y = (fderiv ℝ Ψ (Ψ.symm y)).inverse := by
  have a := (h.smooth.differentiable (by norm_num) (Ψ.symm y)).hasFDerivAt.comp y
    (h.backward.differentiable (by norm_num) y).hasFDerivAt
  have eq := a.unique (show HasFDerivAt (Ψ ∘ Ψ.symm) (ContinuousLinearMap.id ℝ Space) y by
    simpa only [Homeomorph.self_comp_symm] using hasFDerivAt_id (𝕜 := ℝ) y)
  ext v : 1
  rw [← (h.invert (Ψ.symm y)).inverse_apply_self (fderiv ℝ Ψ.symm y v),
    show fderiv ℝ Ψ (Ψ.symm y) (fderiv ℝ Ψ.symm y v) = v from DFunLike.congr_fun eq v]

def segmentCorrection (Ψ : Space ≃ₜ Space) (W : Space → Space) (y : Space) :=
  primitiveSegment W (y,Ψ.symm y)

theorem RegularMove.segment_deriv (h : RegularMove Ψ) (cw : ContDiff ℝ 2 W)
    (op : IsOpen Ω) (cv : Convex ℝ Ω)
    (eq : EqOn W H Ω) (curl : ∀ x ∈ Ω, fieldCurl W x = 0)
    {y : Space} (hy : y ∈ Ω) (hx : Ψ.symm y ∈ Ω) :
    HasFDerivAt (segmentCorrection Ψ W) (innerSL ℝ (transported Ψ H y - H y)) y := by
  let ω := fun x => innerSL ℝ (W x)
  have d (x) : HasFDerivAt ω ((innerSL ℝ).comp (fderiv ℝ W x)) x :=
    (innerSL ℝ).hasFDerivAt.comp x (cw.differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨u,du⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op
    (fun x _ => (d x).differentiableAt.differentiableWithinAt) (by
      intro x m v w
      rw [(d x).fderiv]
      exact inner_apply_symm_of_curlOp_eq_zero (curl x m) v w)
  have a : segmentCorrection Ψ W =ᶠ[𝓝 y] (u ∘ Ψ.symm - u) := by
    filter_upwards [op.mem_nhds hy, Ψ.symm.continuous.continuousAt (op.mem_nhds hx)] with z hz gz
    apply segment_primitive du cw.continuous
    intro t ht
    rw [show z + t • (Ψ.symm z - z) = (1-t) • z + t • Ψ.symm z by module]
    exact cv hz gz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have b := ((du _ hx).comp y (h.backward.differentiable (by norm_num) y).hasFDerivAt).sub (du y hy)
  refine (show HasFDerivAt (u ∘ Ψ.symm - u) _ y from ?_).congr_of_eventuallyEq a
  convert b using 1
  ext v
  simp only [ω,transported,map_sub,sub_apply,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply,ContinuousLinearMap.adjoint_inner_left,
    h.deriv_symm,eq hx,eq hy]


private theorem small_collar (c : Continuous (fun p : X × Space => D p.1 p.2))
    (a : IsCompact (C ∩ L)) {δ : ℝ} (pδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : X), ∀ x ∈ C ∩ L, ‖D t x‖ < δ := by
    have m : ({0} : Set X) ×ˢ (C ∩ L) ⊆ {p : X × Space | ‖D p.1 p.2‖ < δ} := by
      rintro ⟨t,x⟩ ⟨rfl : t = 0,_⟩
      change ‖D 0 x‖ < δ
      simpa using pδ
    obtain ⟨V,T,v,_,m',n,sub⟩ := generalized_tube_lemma isCompact_singleton a
      (isOpen_lt c.norm continuous_const) m
    filter_upwards [v.mem_nhds (m' (mem_singleton _))] with t ht x hx
    change (t,x) ∈ {p : X × Space | ‖D p.1 p.2‖ < δ}
    exact sub (show (t,x) ∈ V ×ˢ T from ⟨ht,n hx⟩)

theorem uniform_transport_primitive (cp : IsCompact L)
    (c : Continuous (fun p : X × Space => D p.1 p.2)) (fix : ∀ t y, y ∉ L → D t y = 0)
    (cl : IsClosed C)
    {Ω : Set Space} (op : IsOpen Ω) (inc : C ∩ L ⊆ Ω) :
    ∀ᶠ t in 𝓝 (0 : X), ∀ Ψ : Space ≃ₜ Space, (∀ y, Ψ y = y + D t y) → RegularMove Ψ →
      ∀ H : Space → Space, ContDiffOn ℝ 2 H Ω → (∀ x ∈ Ω, fieldCurl H x = 0) →
      ∃ ζ : Space → ℝ, ContDiff ℝ 2 ζ ∧ HasCompactSupport ζ ∧
        ∀ y ∈ Ψ '' C, HasFDerivAt ζ (innerSL ℝ (transported Ψ H y - H y)) y := by
  have a : IsCompact (C ∩ L) := cp.inter_left cl
  obtain ⟨δ,pδ,b⟩ := a.exists_cthickening_subset_open op inc
  have small := small_collar D c a pδ
  filter_upwards [small] with t ht Ψ e r H ch curl
  obtain ⟨W,cw,_,eq⟩ := cut_regular (a.cthickening (r := δ)) op b le_rfl ch
  have off (y) (m : y ∉ L) : Ψ.symm y = y := by
    apply Ψ.injective
    rw [Ψ.apply_symm_apply,e y,fix t y m,add_zero]
  have z (y) (m : y ∉ L) : segmentCorrection Ψ W y = 0 := by
    simp [segmentCorrection,primitiveSegment,off y m]
  refine ⟨segmentCorrection Ψ W,(primitiveSegment_regular_two cw).comp
    (contDiff_id.prodMk (r.backward.of_le (by norm_num))),hasCompactSupport_of_vanish cp z,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases m : x ∈ L
  · have sub : ball x δ ⊆ cthickening δ (C ∩ L) := fun y hy =>
      mem_cthickening_of_dist_le y x δ _ ⟨hx,m⟩ (mem_ball.mp hy).le
    refine r.segment_deriv cw isOpen_ball (convex_ball x δ)
      (fun y hy => (eq y (sub hy)).self_of_nhds) (fun y hy => ?_) ?_ ?_
    · rw [fieldCurl,(eq y (sub hy)).fderiv_eq]
      exact curl y (b (sub hy))
    · rw [mem_ball,e,dist_eq_norm,add_sub_cancel_left]
      exact ht x ⟨hx,m⟩
    · rw [Ψ.symm_apply_apply]
      exact mem_ball_self pδ
  have g : (⇑Ψ.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds (show x ∈ Lᶜ from m)] with y hy
    exact off y hy
  have f : segmentCorrection Ψ W =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds (show x ∈ Lᶜ from m)] with y hy
    exact z y hy
  rw [e x,fix t x m,add_zero,transported,← r.deriv_symm,g.fderiv_eq,off x m,fderiv_id]
  have ai : (ContinuousLinearMap.id ℝ Space).adjoint = ContinuousLinearMap.id ℝ Space := by
    ext v : 1
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  simpa [ai] using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq f

theorem eventual_transport_primitive (cp : IsCompact L)
    (c : Continuous (fun p : X × Space => D p.1 p.2)) (fix : ∀ t y, y ∉ L → D t y = 0)
    (cl : IsClosed C)
    (h : ∃ Ω : Set Space, IsOpen Ω ∧ C ∩ L ⊆ Ω ∧ ContDiffOn ℝ 2 H Ω ∧
      ∀ x ∈ Ω, fieldCurl H x = 0) :
    ∀ᶠ t in 𝓝 (0 : X), ∀ Ψ : Space ≃ₜ Space, (∀ y, Ψ y = y + D t y) → RegularMove Ψ →
      ∃ ζ : Space → ℝ, ContDiff ℝ 2 ζ ∧ HasCompactSupport ζ ∧
        ∀ y ∈ Ψ '' C, HasFDerivAt ζ (innerSL ℝ (transported Ψ H y - H y)) y := by
  obtain ⟨Ω,op,inc,ch,curl⟩ := h
  filter_upwards [uniform_transport_primitive D cp c fix cl op inc] with t ht Ψ e r
  exact ht Ψ e r H ch curl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
