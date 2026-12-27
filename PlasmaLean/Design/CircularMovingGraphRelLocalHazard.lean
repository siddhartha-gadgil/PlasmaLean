/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalRate

/-! # Local fuel hazards, pointwise removal and total loss -/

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

variable {μ ν : Measure Space} {k : Space × Space → ℝ}
    {f g f' g' : Space → ℝ} {M : ℝ}

/-- Collision hazard of a fixed particle in the other species. -/
def hazard (ν : Measure Space) (k : Space × Space → ℝ) (g : Space → ℝ) (x : Space) :=
  ∫ y, k (x,y) * g y ∂ν

/-- The positive removal term in the first fuel equation. The second fuel
uses the same construction with the two incoming variables swapped. -/
def removal (ν : Measure Space) (k : Space × Space → ℝ) (f g : Space → ℝ) (x : Space) :=
  f x * hazard ν k g x

/-- The hazard is defined by an absolutely integrable integrand at every
first momentum, without a negligible exceptional set. -/
theorem BoundedPair.slice (h : BoundedPair k M) (i : Integrable g ν) (x : Space) :
    Integrable (fun y => k (x,y) * g y) ν :=
  i.bdd_mul (h.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => h.bound (x,y))

/-- Nonnegative hazard for physical populations and nonnegative channels. -/
theorem hazard_nonneg (p : ∀ y, 0 ≤ k y) (b : ∀ᵐ y ∂ν, 0 ≤ g y) (x : Space) :
    0 ≤ hazard ν k g x :=
  integral_nonneg_of_ae (b.mono fun _ hy => mul_nonneg (p _) hy)

/-- The same finite cap controls all incoming momenta. -/
theorem BoundedPair.hazard_bound (h : BoundedPair k M) (j : Integrable g ν) (x : Space) :
    ‖hazard ν k g x‖ ≤ M * normOne ν g := by
  rw [hazard,normOne,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (h.slice j x).norm (j.norm.const_mul _) ?_)
  intro y
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)

/-- Uniform Lipschitz control of the whole hazard function in the L¹
distance of the other incoming momentum density. -/
theorem BoundedPair.hazard_lipschitz (h : BoundedPair k M)
    (j : Integrable g ν) (j' : Integrable g' ν) (x : Space) :
    ‖hazard ν k g x - hazard ν k g' x‖ ≤ M * normOne ν (g-g') := by
  rw [hazard,hazard,← integral_sub (h.slice j x) (h.slice j' x)]
  simp_rw [← mul_sub]
  exact h.hazard_bound (j.sub j') x

/-- The removal density is the first marginal of the joint reaction law. -/
theorem removal_eq (ν : Measure Space) (k : Space × Space → ℝ) (f g : Space → ℝ)
    (x : Space) : removal ν k f g x = ∫ y, pairDensity k f g (x,y) ∂ν := by
  rw [removal,hazard,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [pairDensity]
  ring

/-- Integrability of the removal density for arbitrary L¹ inputs. -/
theorem BoundedPair.removal_integrable [SFinite ν] (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν) : Integrable (removal ν k f g) μ := by
  rw [show removal ν k f g = fun x => ∫ y, pairDensity k f g (x,y) ∂ν from
    funext (removal_eq _ _ _ _)]
  exact (h.integrable i j).integral_prod_left

/-- One removed particle of each fuel per accepted reaction. -/
theorem BoundedPair.removal_count [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν) :
    (∫ x, removal ν k f g x ∂μ) = count μ ν k f g ∧
    (∫ y, removal μ (k ∘ Prod.swap) g f y ∂ν) = count μ ν k f g := by
  constructor
  · simp_rw [removal_eq]
    exact (integral_prod _ (h.integrable i j)).symm
  · simp_rw [removal_eq]
    rw [count,integral_prod_symm _ (h.integrable i j)]
    refine integral_congr_ae (ae_of_all _ fun y =>
      integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [pairDensity,Function.comp_apply,Prod.swap_prod_mk]
    ring

/-- The exact density loss is Lipschitz in L¹. Marginalizing the reaction
law cannot increase its variation. -/
theorem BoundedPair.removal_lipschitz [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν)
    (i' : Integrable f' μ) (j' : Integrable g' ν) :
    normOne μ (removal ν k f g - removal ν k f' g') ≤
      pairError μ ν M f g f' g' := by
  refine le_trans ?_ (h.pair_lipschitz i j i' j')
  have a := h.integrable i j
  have b := h.integrable i' j'
  have d := (a.sub b).norm
  unfold normOne
  rw [integral_prod _ d]
  refine integral_mono_ae
    (((h.removal_integrable i j).sub (h.removal_integrable i' j')).norm)
    d.integral_prod_left ?_
  filter_upwards [a.prod_right_ae,b.prod_right_ae] with x hx hx'
  simp only [Pi.sub_apply,removal_eq]
  rw [← integral_sub hx hx']
  exact norm_integral_le_integral_norm _

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
