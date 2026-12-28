/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketInput

/-! # Cartesian identification of the spatial moments in the cone comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

def cart (y : ℝ × Cone.Tangent) := stack y.2 y.1

theorem cart_preserves :
    MeasurePreserving cart (volume.prod volume) volume :=
  stack_preserving.comp Measure.measurePreserving_swap

theorem cart_embedding : MeasurableEmbedding cart :=
  cart_preserves.measurable.measurableEmbedding fun p q h => by
    have j := congrArg (fun z : Space => (z 2,lateral z)) h
    simpa only [cart,stack_axis,lateral_stack] using j

theorem spatial_integral {F : Space → ℝ} (i : Integrable F) :
    (∫ x, F x) = ∫ z, ∫ x, F (stack x z) := by
  rw [← cart_preserves.integral_comp cart_embedding]
  exact integral_prod _ (cart_preserves.integrable_comp_of_integrable i)

theorem gap_meas (f : Cone.Box) : Measurable (gap f) :=
  f.meas.comp (measurable_fst.prodMk
    (((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.measurable.comp measurable_snd).prodMk
      (lateral_meas.comp measurable_snd)))

theorem gap_stack (f : Cone.Box) (t z : ℝ) (x : Cone.Tangent) :
    gap f (t,stack x z) = f.val t z x := by simp only [gap,lateral_stack,stack_axis]

def transverse (f : Cone.Box) (t : ℝ) (x : Space) :=
  Cone.beta (lateral x) * gap f (t,x)

theorem horizontal {f : Cone.Box} {t : ℝ} (j : Integrable (f.column t)) :
    Integrable (transverse f t) ∧ (∫ x, transverse f t x) = f.mass t := by
  have m : Measurable (transverse f t) :=
    (Cone.beta_smooth.continuous.measurable.comp lateral_meas).mul
      ((gap_meas f).comp (measurable_const.prodMk measurable_id))
  have i : Integrable (transverse f t) := by
    rw [← cart_preserves.integrable_comp m.aestronglyMeasurable]
    refine (integrable_prod_iff
      (m.comp cart_preserves.measurable).aestronglyMeasurable).mpr ?_
    simp only [Function.comp_apply,cart,transverse,lateral_stack,gap_stack]
    refine ⟨ae_of_all _ fun z => f.integ t z,?_⟩
    have e (z : ℝ) (x : Cone.Tangent) :
        ‖Cone.beta x * f.val t z x‖ = Cone.beta x * f.val t z x :=
      Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (f.nonneg _ _ _))
    simp_rw [e]
    exact j
  refine ⟨i,?_⟩
  rw [spatial_integral i]
  simp only [transverse,lateral_stack,gap_stack,Cone.Box.mass,Cone.Box.column,Cone.col]

theorem spatial_pos (f : Cone.Box) (t : ℝ) (x : Space) : 0 ≤ transverse f t x :=
  mul_nonneg (exp_pos _).le (f.nonneg _ _ _)

variable {T : ℝ} {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem localized_integral (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (f : Cone.Box) (t : ℝ) :
    Integrable (fun x => spatial ρ χ x * gap f (t,x)) ∧
    (∫ x, spatial ρ χ x * gap f (t,x)) = sample f ρ χ t := by
  have i := ((spatial_smooth c k).continuous.integrable_of_hasCompactSupport
    (spatial_compact c k) (μ := volume)).mul_bdd
      ((gap_meas f).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (c := f.bound) (ae_of_all _ fun x => by
        change ‖gap f (t,x)‖ ≤ f.bound
        rw [Real.norm_of_nonneg (show 0 ≤ gap f (t,x) from f.nonneg _ _ _)]
        exact f.le _ _ _)
  refine ⟨i,?_⟩
  change Integrable (fun x => spatial ρ χ x * gap f (t,x)) at i
  rw [spatial_integral i,sample]
  simp only [spatial,stack_axis,lateral_stack,gap_stack,mul_assoc,integral_const_mul]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
