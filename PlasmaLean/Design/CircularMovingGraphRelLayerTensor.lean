/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerSphere

/-! # Integrating an arbitrary finite traceless symmetric combination -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} [IsFiniteMeasure μ] {w : Space → ℝ}
variable {ι : Type} [Fintype ι] (c : ι → ℝ) (b : ι → Space)

theorem tensor_cont : Continuous (tensor c b) := by
  unfold tensor
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (tracefree_cont (b i)))

theorem tensor_even (u : Space) : tensor c b (-u) = tensor c b u := by
  simp [tensor,tracefree,inner_neg_right]

theorem Radial.tensor_mean (h : Radial μ w) :
    (∫ u, w u * tensor c b u ∂μ) = 0 := by
  have i (j : ι) : Integrable (fun u => w u * (c j * tracefree (b j) u)) μ :=
    h.integrable (h.continuous.mul (continuous_const.mul (tracefree_cont _)))
  simp only [tensor,Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun j _ => i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [mul_left_comm _ (c j),integral_const_mul,h.traceless,mul_zero]

theorem Radial.tensor_stress (h : Radial μ w) (x : Space) :
    (∫ u, w u * (tensor c b u * ⟪x,u⟫^2) ∂μ) =
      (2/15)*radiusMoment μ w 4 * tensor c b x := by
  have i (j : ι) : Integrable
      (fun u => w u * (c j * tracefree (b j) u * ⟪x,u⟫^2)) μ :=
    h.integrable (h.continuous.mul ((continuous_const.mul (tracefree_cont _)).mul
      (by fun_prop : Continuous (fun u => ⟪x,u⟫^2))))
  simp only [tensor,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun j _ => i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc (c j),mul_left_comm _ (c j),integral_const_mul,h.quadrupole]

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
