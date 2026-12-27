/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveMass

/-! # Removal of a momentum puncture in compact integrated inequalities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T b C A : ℝ} {K : Set Space} {f : Domain → ℝ} {g : ℝ → Domain → ℝ}

def mask (b : ℝ) (f : Domain → ℝ) (z : Domain) := χ b z.2.2 * f z

theorem integrable_mask (i : Integrable f (region T K)) (l : 0 < b) :
    Integrable (mask b f) (region T K) :=
  i.bdd_mul ((smooth l).continuous.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun z => norm_le b z.2.2)

theorem mask_limit (i : Integrable f (region T K)) :
    Tendsto (fun b => ∫ z, mask b f z ∂region T K) (𝓝[>] 0)
      (𝓝 (∫ z, f z ∂region T K)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
  · filter_upwards [self_mem_nhdsWithin] with b l
    exact (integrable_mask i l).aestronglyMeasurable
  · exact Eventually.of_forall fun b => ae_of_all _ fun z => by
      rw [mask,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_le _ _)
  · exact i.norm
  · filter_upwards [ae_momentum T K] with z u
    simpa only [mask,one_mul] using (pointwise u).mul_const (f z)

/-- Explicit quadratic cost in the puncture radius, including the joint integral
over the time window and the compact spatial region. -/
theorem force_mass (k : IsCompact K) (i : Integrable f (region T K))
    (j : ∀ b : ℝ, 0 < b → AEStronglyMeasurable (g b) (region T K))
    (c : 0 ≤ C)
    (d : ∀ b : ℝ, 0 < b → ∀ᵐ z ∂region T K, ‖g b z - mask b f z‖ ≤ C * cost b z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : ℝ, 0 < b → Integrable (g b) (region T K) ∧
      (∫ z, ‖g b z - mask b f z‖ ∂region T K) ≤ D*b^2 := by
  obtain ⟨U,u,v⟩ := region_slope T k
  refine ⟨C*U,mul_nonneg c u,fun b l => ?_⟩
  have m := integrable_mask i l
  have q := (v b l).1.const_mul C
  have h : Integrable (fun z => g b z - mask b f z) (region T K) :=
    q.mono' ((j b l).sub m.aestronglyMeasurable) (d b l)
  refine ⟨by exact (h.add m).congr (ae_of_all _ fun z => sub_add_cancel (g b z) (mask b f z)), (integral_mono_ae h.norm q (d b l)).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (v b l).2 c

theorem force_limit (k : IsCompact K) (i : Integrable f (region T K))
    (j : ∀ b : ℝ, 0 < b → AEStronglyMeasurable (g b) (region T K))
    (c : 0 ≤ C)
    (d : ∀ b : ℝ, 0 < b → ∀ᵐ z ∂region T K, ‖g b z - mask b f z‖ ≤ C * cost b z) :
    Tendsto (fun b => ∫ z, g b z ∂region T K) (𝓝[>] 0)
      (𝓝 (∫ z, f z ∂region T K)) := by
  obtain ⟨D,_,h⟩ := force_mass k i j c d
  have e : Tendsto (fun b => (∫ z, g b z ∂region T K) - ∫ z, mask b f z ∂region T K)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun b => D*b^2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with b l
      rw [← integral_sub (h b l).1 (integrable_mask i l)]
      exact (norm_integral_le_integral_norm _).trans (h b l).2
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id : Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0)) |>.pow 2).const_mul D
  simpa only [sub_add_cancel,zero_add] using e.add (mask_limit i)

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
