/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarRay

/-! # Transport of bounded measurable planar profiles and sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

variable {T σ : ℝ} {J : ℝ × ℝ → ℝ} {I : ℝ → ℝ}

def shear (σ : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun z := (z.1,z.2+σ*z.1)
  invFun z := (z.1,z.2-σ*z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by change Measurable (fun z : ℝ × ℝ => (z.1,z.2+σ*z.1)); fun_prop
  measurable_invFun := by change Measurable (fun z : ℝ × ℝ => (z.1,z.2-σ*z.1)); fun_prop

theorem shear_preserves (σ T : ℝ) :
    MeasurePreserving (⇑(shear σ)) (slab T) (slab T) :=
  (MeasurePreserving.id (volume.restrict (Ioc 0 T))).skew_product
    (g:=fun s x => x+σ*s) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun s => (measurePreserving_add_right volume (σ*s)).map_eq)

theorem by_rays {f : ℝ × ℝ → ℝ} (i : Integrable f (slab T)) (σ : ℝ) :
    (∫ z, f z ∂slab T) = ∫ x, ∫ t in Ioc 0 T, f (t,x+σ*t) := by
  rw [← (shear_preserves σ T).integral_comp' f]
  exact integral_prod_symm _ ((shear_preserves σ T).integrable_comp_of_integrable i)

/-- Uniform boundedness here is needed only for an individual stopped
solution. The constants will disappear in the null estimate. -/
def Bounded {α : Type*} [MeasurableSpace α] (f : α → ℝ) :=
  Measurable f ∧ ∃ D : ℝ, ∀ x, ‖f x‖ ≤ D

theorem Bounded.positive {α : Type*} [MeasurableSpace α] {f : α → ℝ} (h : Bounded f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖f x‖ ≤ D := by
  obtain ⟨M,m⟩ := h.2
  exact ⟨|M|,abs_nonneg _,fun x => (m x).trans (le_abs_self _)⟩

theorem Bounded.interval (j : Bounded J) (σ x T : ℝ) :
    IntervalIntegrable (fun t => J (t,x+σ*t)) volume 0 T := by
  obtain ⟨C,c⟩ := j.2
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound (by finiteness)
    (j.1.comp (show Measurable (fun t => (t,x+σ*t)) by fun_prop)).aestronglyMeasurable C
    (ae_of_all _ fun _ => c _)

def driven (σ : ℝ) (J : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  -(∫ s in Ioc 0 z.1, J (s,z.2-σ*(z.1-s)))

def mode (σ : ℝ) (I : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  I (z.2-σ*z.1) + driven σ J z

theorem driven_on (σ x : ℝ) (J : ℝ × ℝ → ℝ) (p : 0 ≤ T) :
    driven σ J (T,x+σ*T) = -(∫ s in (0:ℝ)..T, J (s,x+σ*s)) := by
  rw [driven,intervalIntegral.integral_of_le p]
  simp only [show ∀ s : ℝ, x+σ*T-σ*(T-s) = x+σ*s by intro s; ring]

theorem mode_on (σ x : ℝ) (I : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (p : 0 ≤ T) :
    mode σ I J (T,x+σ*T) = I x - ∫ s in (0:ℝ)..T, J (s,x+σ*s) := by
  simp only [mode,driven_on σ x J p,add_sub_cancel_right]
  rfl

theorem driven_meas (σ : ℝ) (j : Measurable J) : Measurable (driven σ J) := by
  have d : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Ioc 0 p.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have m := (j.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
    (p.2,p.1.2-σ*(p.1.1-p.2))) by fun_prop)).indicator d
  have l := (m.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable.neg
  have eq : driven σ J = fun z => -(∫ s, (Ioc 0 z.1).indicator
      (fun s => J (s,z.2-σ*(z.1-s))) s) := by
    funext z
    rw [driven,integral_indicator measurableSet_Ioc]
  rw [eq]
  exact l

theorem mode_meas (σ : ℝ) (i : Measurable I) (j : Measurable J) :
    Measurable (mode σ I J) :=
  (i.comp (show Measurable (fun z : ℝ × ℝ => z.2-σ*z.1) by fun_prop)).add
    (driven_meas σ j)

theorem driven_bound (σ : ℝ) (j : Bounded J) (T : ℝ) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖driven σ J (t,x)‖ ≤ D := by
  obtain ⟨C,p,c⟩ := j.positive
  refine ⟨C*T,fun t ht x => ?_⟩
  rw [driven,norm_neg]
  refine (norm_setIntegral_le_of_norm_le_const (by finiteness) (fun _ _ => c _)).trans ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
  exact mul_le_mul_of_nonneg_left ht.2 p

theorem mode_bound (σ : ℝ) (i : Bounded I) (j : Bounded J) (T : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖mode σ I J (t,x)‖ ≤ D := by
  obtain ⟨C,c⟩ := driven_bound σ j T
  obtain ⟨M,m⟩ := i.2
  exact ⟨|M+C|,abs_nonneg _,fun t ht x => (norm_add_le ..).trans
    ((add_le_add (m _) (c t ht x)).trans (le_abs_self _))⟩

end Line
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
