/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterGradient

/-! # First derivatives of the incident rate on a fixed momentum box -/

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

/-- Fixed momentum window used for the integrals of each fuel separately. -/
def fuelBox : Set Space := closedBall 0 62000

/-- The joint box is exactly the product in the maximum norm. -/
theorem incoming_prod : incomingBox = fuelBox ×ˢ fuelBox := by
  ext z
  simp only [incomingBox,fuelBox,mem_prod,mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]

/-- Integral of a single fuel profile over the fixed launch window. -/
def fuelSize (f : Space → ℝ) := ∫ x in fuelBox, ‖f x‖

/-- Momentum derivative norm of a fuel in the same fixed window. -/
def fuelVariation (f : Space → ℝ) := ∫ x in fuelBox, ‖fderiv ℝ f x‖

variable {f g : Space → ℝ} {k : Space × Space → ℝ} {K : ℝ}

/-- The gradient of the tensor product has one term for each incoming species. -/
theorem tensor_gradient (r : Differentiable ℝ f) (t : Differentiable ℝ g)
    (z : Space × Space) :
    ‖fderiv ℝ (fun x : Space × Space => f x.1 * g x.2) z‖ ≤
      ‖f z.1‖ * ‖fderiv ℝ g z.2‖ + ‖fderiv ℝ f z.1‖ * ‖g z.2‖ := by
  have u := gradient_comp r differentiable_fst z
  have v := gradient_comp t differentiable_snd z
  rw [fderiv_fst] at u
  rw [fderiv_snd] at v
  have a := u.trans (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le _ _ _))
  have b := v.trans (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_snd_le _ _ _))
  have e := gradient_mul (r.comp differentiable_fst) (t.comp differentiable_snd) z
  rw [mul_comm _ ‖g z.2‖]
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left b (norm_nonneg _))
    (mul_le_mul_of_nonneg_left a (norm_nonneg _)))

/-- No product of two derivatives occurs in the first-order bound. -/
theorem firstSize_pair_bound (r : Differentiable ℝ f) (t : Differentiable ℝ g)
    (d : Differentiable ℝ k) {z : Space × Space} (b : firstSize k z ≤ K) :
    firstSize (pairDensity k f g) z ≤
      K * (‖f z.1‖*‖g z.2‖ + ‖f z.1‖*‖fderiv ℝ g z.2‖ + ‖fderiv ℝ f z.1‖*‖g z.2‖) := by
  let L := fun x : Space × Space => f x.1 * g x.2
  have l : Differentiable ℝ L := (r.comp differentiable_fst).mul (t.comp differentiable_snd)
  have e : ‖L z‖ = ‖f z.1‖ * ‖g z.2‖ := norm_mul _ _
  have a : ‖k z‖ ≤ K := (le_add_of_nonneg_right (norm_nonneg _)).trans b
  change ‖k z * L z‖ + ‖fderiv ℝ (fun x => k x * L x) z‖ ≤ _
  rw [norm_mul]
  refine (add_le_add le_rfl (gradient_mul d l z)).trans ?_
  have v := mul_le_mul a (tensor_gradient r t z)
    (norm_nonneg _) ((norm_nonneg _).trans a)
  have p := mul_le_mul_of_nonneg_right b (mul_nonneg (norm_nonneg (f z.1))
    (norm_nonneg (g z.2)))
  rw [e]
  unfold firstSize at p
  dsimp only [L]
  linarith only [p,v]

/-- Quantitative incident estimate used after changing variables back. -/
theorem firstSize_pair (r : ContDiff ℝ 1 f) (t : ContDiff ℝ 1 g)
    (d : ContDiff ℝ 1 k) (b : ∀ z ∈ incomingBox, firstSize k z ≤ K)
    (h : Function.support (pairDensity k f g) ⊆ incomingBox) :
    (∫ z, firstSize (pairDensity k f g) z) ≤
      K * (fuelSize f * fuelSize g + fuelSize f * fuelVariation g +
        fuelVariation f * fuelSize g) := by
  have v (u : Space → ℝ) (s : ContDiff ℝ 1 u) :
      IntegrableOn (fun x => ‖u x‖) fuelBox ∧
      IntegrableOn (fun x => ‖fderiv ℝ u x‖) fuelBox :=
    ⟨s.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _),
      (s.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)⟩
  obtain ⟨i,j⟩ := v f r
  obtain ⟨i',j'⟩ := v g t
  have a := i.mul_prod i'
  have e := i.mul_prod j'
  have l := j.mul_prod i'
  have ae := a.add e
  simp only [Pi.add_def] at ae
  have u := firstSize_support h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := incomingBox)
      (fun x hx => Classical.byContradiction fun nz => hx (u nz)),
    incoming_prod,Measure.volume_eq_prod Space Space,← Measure.prod_restrict,
    fuelSize,fuelSize,fuelVariation,fuelVariation,
    ← integral_prod_mul,← integral_prod_mul,← integral_prod_mul,
    ← integral_add a e,← integral_add ae l,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => add_nonneg (norm_nonneg _)
    (norm_nonneg _)) (((a.add e).add l).const_mul _) ?_
  rw [Measure.prod_restrict,← incoming_prod]
  exact (ae_restrict_mem box_compact.measurableSet).mono fun z hz =>
    firstSize_pair_bound (r.differentiable (by simp)) (t.differentiable (by simp))
      (d.differentiable (by simp)) (b z hz)

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
