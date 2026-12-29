/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerTensor

/-! # Counts and dipole readings of the modulated launch law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}
variable {ι : Type} [Fintype ι] (c : ι → ℝ) (b : ι → Space)
variable (N : ℝ) (a : Space)

theorem shape_cont : Continuous (shape N a c b) :=
  (continuous_const.add (continuous_const.inner (𝕜:=ℝ) continuous_id)).add (tensor_cont c b)

theorem Radial.shape_mean (h : Radial μ w) :
    (∫ u, w u * shape N a c b u ∂μ) = N * (∫ u, w u ∂μ) := by
  have d := tensor_cont c b
  have j := h.continuous
  have i : Integrable (fun u => w u * (N + ⟪a,u⟫)) μ := h.integrable (by fun_prop)
  have l : Integrable (fun u => w u * tensor c b u) μ := h.integrable (by fun_prop)
  have m : Integrable (fun u => w u * ⟪a,u⟫) μ := h.integrable (by fun_prop)
  have k := h.odd (f:=fun u => ⟪a,u⟫) (fun _ => inner_neg_right _ _)
  simp_rw [shape,mul_add _ (N + _)]
  rw [integral_add i l,h.tensor_mean c b,add_zero]
  simp_rw [mul_add]
  rw [integral_add ((h.integrable j).mul_const N) m,k,add_zero,integral_mul_const,mul_comm]

theorem Radial.dipole (h : Radial μ w) (x : Space) :
    (∫ u, w u * (shape N a c b u * ⟪x,u⟫) ∂μ) =
      radiusMoment μ w 2 / 3 * ⟪a,x⟫ := by
  let f := fun u => (N + tensor c b u) * ⟪x,u⟫
  have d := tensor_cont c b
  have j := h.continuous
  have i : Integrable (fun u => w u * f u) μ := h.integrable (by unfold f; fun_prop)
  have m : Integrable (fun u => w u * (⟪a,u⟫ * ⟪x,u⟫)) μ := h.integrable (by fun_prop)
  have e := h.odd (f:=f) (fun u => by simp [f,tensor_even,inner_neg_right])
  rw [← h.pair a x,← zero_add (∫ u, w u * (⟪a,u⟫ * ⟪x,u⟫) ∂μ),← e,
    ← integral_add i m]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [shape,f]
  ring

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
