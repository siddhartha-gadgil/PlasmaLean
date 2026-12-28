/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellEquations

/-! # Distributional solenoidality of the incident sheet in physical space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

open Column Column.Sheet Cone
variable (c : Coordinates) {D : Set Space} {f : Space → ℝ}

theorem transverse_cancel (k : IsCompact D) (d : ContDiff ℝ 1 f) (o : ∀ x ∉ D, f x = 0)
    (s : ℝ) (w : Tangent) :
    (∫ v, fderiv ℝ f (c.point v s) (Plane.side c w)) = 0 := by
  let g := fun v => f (c.point v s)
  have q : ContDiff ℝ 1 g := by
    have e : g = fun v => f (Plane.side c v + c.point 0 s) := by
      funext v
      exact congrArg f (Plane.point_side c v s)
    rw [e]
    exact d.comp ((Plane.side c).contDiff.add contDiff_const)
  have a : HasCompactSupport g := by
    obtain ⟨M,m⟩ := Plane.in_bounds c k
    refine HasCompactSupport.intro (isCompact_closedBall (0:Tangent) M) ?_
    intro v hv
    exact o _ fun h => hv (mem_closedBall_zero_iff.mpr (m v s h).1)
  have j : Integrable (fderiv ℝ g) :=
    (q.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (a.fderiv ℝ)
  have l := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1:ℝ)) (g := g) (v := w) (by simp)
    (by simpa using j.apply_continuousLinearMap w)
    (by simpa using q.continuous.integrable_of_hasCompactSupport a)
    (fun _ _ => differentiableAt_const _) (fun x _ => q.differentiable one_ne_zero x)
  have e (v : Tangent) : fderiv ℝ g v w = fderiv ℝ f (c.point v s) (Plane.side c w) := by
    have b : HasFDerivAt (fun v => c.point v s) (Plane.side c) v := by
      rw [funext (fun y => Plane.point_side c y s)]
      exact (Plane.side c).hasFDerivAt.add_const _
    exact DFunLike.congr_fun ((d.differentiable one_ne_zero _).hasFDerivAt.comp v b).fderiv w
  simp_rw [← e]
  simpa using l

theorem incident_solenoidal {A : ℝ} {B : ℝ → Space}
    (k : IsCompact D) (a : Line.Incident B A) (t : ∀ s, B s 2 = 0) :
    Solenoidal D (Plane.trace c B) := by
  intro f d o
  let F := fun x => ⟪Plane.trace c B x,gradient f x⟫
  have i : Integrable F := by
    have g := (gradient_test d).1.continuous
    have j : HasCompactSupport (gradient f) :=
      ((HasCompactSupport.intro k o).fderiv ℝ).comp_left
        (map_zero (InnerProductSpace.toDual ℝ Space).symm)
    have u : Measurable (Plane.trace c B) :=
      c.O.symm.continuous.measurable.comp (a.1.comp c.frame.measurable.snd)
    have v : Continuous (fun p : Space × Space => ⟪p.1,p.2⟫) :=
      continuous_fst.inner continuous_snd
    refine ((g.integrable_of_hasCompactSupport j).norm.const_mul A).mono'
      (v.measurable.comp (u.prodMk g.measurable)).aestronglyMeasurable ?_
    filter_upwards with x
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Plane.trace,c.O.symm.norm_map]
    exact a.2 _
  have p := c.frame_preserving.symm c.frame
  rw [Measure.volume_eq_prod] at p
  refine (p.integral_comp c.frame.symm.measurableEmbedding F).symm.trans ?_
  rw [integral_prod_symm (fun y => F (c.frame.symm y)) (p.integrable_comp_of_integrable i)]
  apply integral_eq_zero_of_ae
  filter_upwards with s
  refine (integral_congr_ae ?_).trans (transverse_cancel c k (d.of_le (by norm_num)) o s
    (lateral (B s)))
  filter_upwards with v
  have e : c.axial (c.frame.symm (v,s)) = s :=
    congrArg Prod.snd (c.frame.apply_symm_apply (v,s))
  have h : c.O.symm (B s) = Plane.side c (lateral (B s)) := by
    rw [← Plane.normal_displacement c (B s),t,zero_smul,zero_add]
    rfl
  rw [show F (c.frame.symm (v,s)) =
      ⟪c.O.symm (B (c.axial (c.frame.symm (v,s)))),gradient f (c.frame.symm (v,s))⟫ from rfl,
    e,h,real_inner_comm,inner_gradient_left]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
