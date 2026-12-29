/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerDipole

/-! # Directional pressure tensor including the traceless perturbation -/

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

theorem Radial.stress (h : Radial μ w) (x : Space) :
    (∫ u, w u * (shape N a c b u * ⟪x,u⟫^2) ∂μ) =
      N * (radiusMoment μ w 2 / 3) * ‖x‖^2 +
        (2/15)*radiusMoment μ w 4 * tensor c b x := by
  let f := fun u => ⟪a,u⟫ * ⟪x,u⟫^2
  have d := tensor_cont c b
  have j := h.continuous
  have i : Integrable (fun u => w u * f u) μ := h.integrable (by unfold f; fun_prop)
  have m : Integrable (fun u => w u * (tensor c b u * ⟪x,u⟫^2)) μ := h.integrable (by fun_prop)
  have r : Integrable (fun u => N * (w u * ⟪x,u⟫^2) + w u * f u) μ :=
    ((h.power_int 2 x).const_mul _).add i
  have e := h.odd (f:=f) (fun u => by simp [f,inner_neg_right])
  rw [mul_assoc N,← h.second x,projection,← h.tensor_stress c b x,
    ← add_zero (N * _),← e,← integral_const_mul,← integral_add ((h.power_int 2 x).const_mul _) i,
    ← integral_add r m]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [shape,f]
  ring

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
