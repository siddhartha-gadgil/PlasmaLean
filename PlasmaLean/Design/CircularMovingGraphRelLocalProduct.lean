/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalKernel

/-! # Continuous boosted product tests on physical incident pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

/-- The alpha momentum in the laboratory frame after isotropic emission. -/
def alpha (p : Space × Space) (dir : Direction) : Space :=
  let r := Collision.labFrame p
  let w := Collision.kstar r.W • (dir : Space)
  r.momentum (Collision.h r.W) w

/-- Neutron momentum from the same event in the opposite centre direction. -/
def neutron (p : Space × Space) (dir : Direction) : Space :=
  let r := Collision.labFrame p
  let w := Collision.kstar r.W • (dir : Space)
  r.momentum (r.W - Collision.h r.W) (-w)

/-- The laboratory outputs agree with the product kernels on the standard draws. -/
theorem products_momenta (θ : ℝ) (z : Space × Space) :
    alpha (momenta θ z) = outAlpha θ z ∧ neutron (momenta θ z) = outNeutron θ z :=
  ⟨rfl,rfl⟩

/-- Continuity of all components of the laboratory frame. -/
theorem frame_continuous :
    Continuous (fun p => (Collision.labFrame p).P) ∧
    Continuous (fun p => (Collision.labFrame p).U) ∧
    Continuous (fun p => (Collision.labFrame p).W) := by
  have e := energy_smooth.continuous.fun_add (continuous_const (y := Collision.M))
  simp only [energy,sub_add_cancel] at e
  refine ⟨continuous_fst.add continuous_snd,?_,e⟩
  unfold Collision.labFrame Collision.Frame.fromLab Collision.H
  dsimp only
  fun_prop

/-- Continuity in the incident pair and the common emission angle, including
arbitrarily close incoming velocities. -/
theorem products_continuous :
    Continuous (Function.uncurry alpha) ∧ Continuous (Function.uncurry neutron) := by
  let r := fun x : (Space × Space) × Direction => Collision.labFrame x.1
  obtain ⟨P,U,W⟩ := frame_continuous
  have p : Continuous (fun x => (r x).P) := P.comp continuous_fst
  have u : Continuous (fun x => (r x).U) := U.comp continuous_fst
  have v : Continuous (fun x => (r x).W) := W.comp continuous_fst
  have a : Continuous (fun x => Collision.h (r x).W) :=
    (((v.pow 2).add continuous_const).sub continuous_const).div (continuous_const.mul v)
      (fun x => (mul_pos (by norm_num) (r x).center_pos).ne')
  have w : Continuous (fun x => Collision.kstar (r x).W • (x.2 : Space)) :=
    ((a.pow 2).sub continuous_const).sqrt.smul (continuous_subtypeVal.comp continuous_snd)
  have boost (e : (Space × Space) × Direction → ℝ) (ce : Continuous e)
      (d : (Space × Space) × Direction → Space) (cd : Continuous d) :
      Continuous (fun x => (r x).momentum (e x) (d x)) := by
    have l := (p.inner cd).div (u.add v)
      (fun x => (add_pos (r x).lab_pos (r x).center_pos).ne')
    exact cd.add (((ce.add l).div v (fun x => (r x).center_pos.ne')).smul p)
  exact ⟨boost _ a _ w,boost _ (v.sub a) _ w.neg⟩

variable {out : Space × Space → Direction → Space} {f : Space → ℝ}

/-- A momentum test of a product averaged over the common isotropic law. -/
def observe (out : Space × Space → Direction → Space) (f : Space → ℝ)
    (p : Space × Space) := ∫ dir, f (out p dir) ∂isotropic

/-- Measurability of a product test on incident pairs. -/
theorem observe_measurable (co : Continuous (Function.uncurry out)) (mf : Measurable f) :
    Measurable (observe out f) := by
  have m : StronglyMeasurable (Function.uncurry (fun p d => f (out p d))) :=
    (mf.comp co.measurable).stronglyMeasurable
  exact (m.integral_prod_right (ν := isotropic)).measurable

/-- An arbitrary bounded test remains bounded with the same constant. -/
theorem observe_bound {C : ℝ} (b : ∀ p, ‖f p‖ ≤ C) (p : Space × Space) :
    ‖observe out f p‖ ≤ C := by
  unfold observe
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := isotropic)
      (f := fun d => f (out p d)) (ae_of_all _ fun _ => b _))

/-- Local compactness in the incident pair and compactness of the direction
sphere yield continuity without a global bound on the test. -/
theorem observe_continuous (co : Continuous (Function.uncurry out)) (cf : Continuous f) :
    Continuous (observe out f) := by
  have c : Continuous (Function.uncurry (fun p d => f (out p d))) := cf.comp co
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨C,b⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_univ (X := Direction))).exists_bound_of_continuousOn c.continuousOn
  refine continuousAt_of_dominated (F := fun y d => f (out y d))
    (Eventually.of_forall fun y => (c.comp (continuous_const.prodMk
      continuous_id)).aestronglyMeasurable) ?_ (integrable_const C) ?_
  · filter_upwards [closedBall_mem_nhds p zero_lt_one] with y hy
    exact ae_of_all _ fun d => b (y,d) ⟨hy,mem_univ _⟩
  · exact ae_of_all _ fun d => (c.comp
      (continuous_id.prodMk continuous_const)).continuousAt

/-- Continuous compact pair kernels for testing either product channel. -/
theorem product_test (c : ℝ) (co : Continuous (Function.uncurry out)) (cf : Continuous f) :
    Continuous (accepted c * observe out f) ∧ HasCompactSupport (accepted c * observe out f) :=
  ⟨(accepted_smooth c).continuous.mul (observe_continuous co cf),
    (accepted_compact c).mul_right⟩

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
