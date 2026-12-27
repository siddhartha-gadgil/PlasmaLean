/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveOuter

/-! # Integrability after joint space and momentum localization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

namespace Outer

variable {T D U : ℝ} {K : Set Space} {ψ φ m h : Domain → ℝ} {V : Domain → Point}
    {ν : ℝ → ℝ} (o : Outer ψ)
include o

theorem base_action (i : Integrable m (region T K)) (v : Measurable V)
    (n : ∀ᵐ z ∂region T K, ‖((1:ℝ),V z)‖ ≤ D) (ν : ℝ → ℝ) :
    Integrable (fun z => m z * action V (diffusive ν) ψ z) (region T K) := by
  obtain ⟨B,_,j⟩ := o.bounds
  simp_rw [o.action_base]
  apply i.mul_bdd (c := B*D) (measurable_stream v ψ).aestronglyMeasurable
  filter_upwards [n] with z t
  have u := (j z).2.1
  exact ((fderiv ℝ ψ z).le_opNorm _).trans
    (mul_le_mul u t (norm_nonneg _) ((norm_nonneg _).trans u))

theorem base_grad (i : Integrable h (region T K)) :
    Integrable (fun z => h z * ‖grad ψ z‖) (region T K) := by
  obtain ⟨B,_,j⟩ := o.bounds
  exact i.mul_bdd (measurable_grad ψ).norm.aestronglyMeasurable (c := B)
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (j z).2.2)

theorem local_action (i : Integrable m (region T K))
    (v : Measurable V) (n : ∀ᵐ z ∂region T K, ‖((1:ℝ),V z)‖ ≤ D)
    (u : AEStronglyMeasurable φ (region T K)) (p : ∀ z, |φ z| ≤ U)
    (d : ∀ᵐ z ∂region T K, DifferentiableAt ℝ φ z)
    (j : Integrable (fun z => m z * action V (diffusive ν) φ z) (region T K)) :
    Integrable (fun z => m z * action V (diffusive ν) (ψ * φ) z) (region T K) := by
  obtain ⟨B,_,w⟩ := o.bounds
  have a := j.bdd_mul o.smooth.continuous.aestronglyMeasurable
    (c := B) (ae_of_all _ fun z => (w z).1)
  have b := (o.base_action i v n ν).bdd_mul u (c := U) (ae_of_all _ p)
  apply (a.add b).congr
  filter_upwards [d] with z t
  rw [Pi.add_apply,o.action_mul V ν t,o.action_base]
  ring

theorem local_grad (i : Integrable h (region T K))
    (p : ∀ z, |φ z| ≤ U)
    (d : ∀ᵐ z ∂region T K, DifferentiableAt ℝ φ z)
    (j : Integrable (fun z => h z * ‖grad φ z‖) (region T K)) :
    Integrable (fun z => h z * ‖grad (ψ * φ) z‖) (region T K) := by
  obtain ⟨B,_,w⟩ := o.bounds
  refine ((j.norm.const_mul B).add ((o.base_grad i).norm.const_mul U)).mono'
    (i.aestronglyMeasurable.mul (measurable_grad _).norm.aestronglyMeasurable) ?_
  filter_upwards [d] with z t
  rw [o.grad_mul t,Pi.add_apply,norm_mul,norm_mul,norm_mul]
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  have e := norm_add_le (ψ z • grad φ z) (φ z • grad ψ z)
  rw [norm_smul,norm_smul] at e
  have e' := e.trans (add_le_add
    (mul_le_mul_of_nonneg_right (show ‖ψ z‖ ≤ B from (w z).1) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (show ‖φ z‖ ≤ U from p z) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left e' (norm_nonneg _)).trans_eq (by ring)

end Outer

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
