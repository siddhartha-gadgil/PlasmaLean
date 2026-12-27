/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveAction

/-! # Removing a radial puncture from the three-dimensional weak balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T C b J : ℝ} {K : Set Space} {V : Domain → Point} {A : Angular}
  {m g h φ : Domain → ℝ}

/-- Data needed after the annular comparison limits. Only the momentum
component of V enters the error, and only the uncut combination has
to be integrable, allowing cancellation in the angular term. -/
structure Data (T : ℝ) (K : Set Space) (V : Domain → Point) (A : Angular)
    (m g h φ : Domain → ℝ) : Prop where
  compact : IsCompact K
  comm : Commutes A
  diff : ∀ᵐ z ∂region T K, DifferentiableAt ℝ φ z
  force : AEStronglyMeasurable (fun z => (V z).2) (region T K)
  pair : AEStronglyMeasurable (fun z => m z * φ z) (region T K)
  coeff : AEStronglyMeasurable h (region T K)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂region T K,
    (|m z| * ‖(V z).2‖ + |h z|) * |φ z| ≤ C
  integrable : Integrable (stage V A m g h φ) (region T K)

namespace Data

variable (a : Data T K V A m g h φ)
include a

theorem measurable (l : 0 < b) :
    AEStronglyMeasurable (stage V A m g h (mask b φ)) (region T K) := by
  have x : AEStronglyMeasurable (fun z : Domain => χ b z.2.2) (region T K) :=
    ((smooth l).continuous.comp proj.continuous).aestronglyMeasurable
  have y : AEStronglyMeasurable
      (fun z : Domain => fderiv ℝ (χ b) z.2.2 (V z).2) (region T K) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((measurable_fderiv ℝ (χ b)).comp proj.continuous.measurable).aestronglyMeasurable.prodMk
        a.force)
  have v := (a.pair.mul y).add (a.coeff.mul
    ((measurable_grad (mask b φ)).aestronglyMeasurable.norm.sub
      (x.mul (measurable_grad φ).aestronglyMeasurable.norm)))
  apply (v.add (integrable_mask a.integrable l).aestronglyMeasurable).congr
  filter_upwards [a.diff] with z d
  exact (sub_eq_iff_eq_add.mp (stage_sub V m g h a.comm l d)).symm

theorem cost_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ᵐ z ∂region T K,
      ‖stage V A m g h (mask b φ) z - mask b (stage V A m g h φ) z‖ ≤ C * cost b z := by
  obtain ⟨C,c,u⟩ := a.bound
  refine ⟨C,c,fun b l => ?_⟩
  filter_upwards [a.diff,u] with z d h'
  exact (stage_error V m g h a.comm l d).trans
    (mul_le_mul_of_nonneg_right h' (norm_nonneg _))

theorem quadratic :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : ℝ, 0 < b →
      Integrable (stage V A m g h (mask b φ)) (region T K) ∧
      (∫ z, ‖stage V A m g h (mask b φ) z - mask b (stage V A m g h φ) z‖
        ∂region T K) ≤ D*b^2 := by
  obtain ⟨C,c,d⟩ := a.cost_bound
  exact force_mass a.compact a.integrable (fun b => a.measurable (b := b)) c d

theorem limit :
    Tendsto (fun b => ∫ z, stage V A m g h (mask b φ) z ∂region T K) (𝓝[>] 0)
      (𝓝 (∫ z, stage V A m g h φ z ∂region T K)) := by
  obtain ⟨C,c,d⟩ := a.cost_bound
  exact force_limit a.compact a.integrable (fun b => a.measurable (b := b)) c d

theorem uncut
    (j : ∀ᶠ b in 𝓝[>] 0, J ≤ ∫ z, stage V A m g h (mask b φ) z ∂region T K) :
    J ≤ ∫ z, stage V A m g h φ z ∂region T K :=
  ge_of_tendsto a.limit j

end Data

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
