/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTrace
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCoupled

/-! # Identification of a weak limit away from the initial interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


/-- The same nonnegative compact kernel is used in the force and the
current equation. Its radius is measured in the spatial coordinates. -/
structure Mollifier (k : MaxwellGroup.Kernel) (h : ℝ) : Prop where
  positive : ∀ x, 0 ≤ k.f x
  mass : (∫ x, k.f x) = 1
  support : ∀ x, k.f x ≠ 0 → ‖x‖ ≤ h

open scoped RealInnerProductSpace

variable {k : MaxwellGroup.Kernel} {h r : ℝ}

namespace Mollifier

theorem unit (m : Mollifier k h) (y : Space) : (∫ x, k.f (y-x)) = 1 := by
  rw [integral_sub_left_eq_self,m.mass]

theorem weighted {F : Space → ℝ} (i : Integrable F) (k : MaxwellGroup.Kernel) (y : Space) :
    Integrable (fun x => k.f (y-x) * F x) := by
  obtain ⟨M,b⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  refine (i.norm.const_mul M).mono'
    ((k.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      i.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)

theorem shifted (k : MaxwellGroup.Kernel) (y : Space) :
    Integrable (fun x => k.f (y-x)) := by
  have m : Integrable k.f := k.smooth.continuous.integrable_of_hasCompactSupport k.compact
  have b (x : Space) : k.f (y-x) = k.f (x-y) := by rw [← k.even (y-x),neg_sub]
  simp_rw [b]
  exact ((measurePreserving_sub_right volume y).integrable_comp m.aestronglyMeasurable).mpr m

theorem average (m : Mollifier k h) (u : State) (y : Space) :
    ‖k.observe u y‖^2 ≤ ∫ x, k.f (y-x)*‖u x‖^2 := by
  let c := ‖k.observe u y‖
  have p : 0 ≤ c := norm_nonneg _
  have l : c ≤ ∫ x, ‖k.f (y-x) • u x‖ := norm_integral_le_integral_norm _
  have r := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*c)
  have i := (k.observe_int u y).norm.const_mul (2*c)
  have j := (weighted (sq_int u) k y).add ((shifted k y).mul_const (c^2))
  have b : (∫ x, 2*c*‖k.f (y-x) • u x‖) ≤
      ∫ x, k.f (y-x)*‖u x‖^2 + k.f (y-x)*c^2 := by
    refine integral_mono i j fun x => ?_
    change 2*c*‖k.f (y-x) • u x‖ ≤ k.f (y-x)*‖u x‖^2 + k.f (y-x)*c^2
    rw [norm_smul,Real.norm_of_nonneg (m.positive _)]
    linarith only [mul_nonneg (m.positive (y-x)) (sq_nonneg (‖u x‖-c))]
  rw [integral_const_mul,integral_add (weighted (sq_int u) k y)
    ((shifted k y).mul_const (c^2)),integral_mul_const,m.unit,one_mul] at b
  change c^2 ≤ _
  linarith only [b,r]

theorem integrable (m : Mollifier k h) (u : State) :
    Integrable (fun p : Space × Space => k.f (p.2-p.1)*‖u p.1‖^2)
      (volume.prod volume) := by
  have t : Measurable fun p : Space × Space => k.f (p.2-p.1) :=
    k.smooth.continuous.measurable.comp (measurable_snd.sub measurable_fst)
  have j : AEStronglyMeasurable (fun p : Space × Space => k.f (p.2-p.1)*‖u p.1‖^2)
      (volume.prod volume) :=
    t.aestronglyMeasurable.mul
      (((Lp.stronglyMeasurable u).norm.pow 2).comp_measurable measurable_fst).aestronglyMeasurable
  refine (integrable_prod_iff j).mpr ⟨?_,?_⟩
  · filter_upwards with x
    have v : Integrable k.f := k.smooth.continuous.integrable_of_hasCompactSupport k.compact
    exact (((measurePreserving_sub_right volume x).integrable_comp v.aestronglyMeasurable).mpr
      v).mul_const (‖u x‖^2)
  change Integrable (fun x => ∫ y : Space, ‖k.f (y-x)*‖u x‖^2‖)
  simp_rw [Real.norm_of_nonneg (mul_nonneg (m.positive _) (sq_nonneg _)),integral_mul_const,
    integral_sub_right_eq_self,m.mass,one_mul]
  exact sq_int u

theorem obs_int (m : Mollifier k h) (u : State) :
    Integrable (fun y => ‖k.observe u y‖^2) := by
  have i := (m.integrable u).integral_prod_right
  have c : Continuous (k.observe u) :=
    k.observe_joint.comp (continuous_id.prodMk continuous_const)
  exact i.mono' (c.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact m.average u y)

theorem total (m : Mollifier k h) (u : State) :
    (∫ y, ‖k.observe u y‖^2) ≤ ∫ x, ‖u x‖^2 := by
  have i := (m.integrable u).integral_prod_right
  refine (integral_mono (m.obs_int u) i (m.average u)).trans_eq ?_
  change (∫ y : Space, ∫ x : Space, k.f (y-x)*‖u x‖^2) = _
  rw [integral_integral_swap (f := fun y x => k.f (y-x)*‖u x‖^2) (m.integrable u).swap]
  simp_rw [integral_mul_const,integral_sub_right_eq_self,m.mass,one_mul]

end Mollifier

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
