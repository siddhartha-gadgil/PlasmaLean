/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedLight

/-! # Instantaneous field norm for the momentum cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T)

/-- The magnetic observation of the Maxwell history, without the stationary winding. -/
def observedB (s : ℝ) : BoundedContinuousFunction Space Space :=
  readB.compLeftContinuousBounded Space (k.observePath u (projIcc 0 T p s))

theorem observedB_cont : Continuous (observedB k p u) :=
  (readB.compLeftContinuousBounded Space).continuous.comp
    ((k.observePath u).continuous.comp continuous_projIcc)

/-- A pointwise bound on the stationary winding suffices here. -/
def size (C : ℝ) (s : ℝ) :=
  1 + |C| + ‖observedE k p u s‖ + ‖observedB k p u s‖

theorem size_cont (C : ℝ) : Continuous (size k p u C) :=
  (continuous_const.add (observedE_cont k p u).norm).add (observedB_cont k p u).norm

theorem size_one (C s : ℝ) : 1 ≤ size k p u C s :=
  ((le_add_of_nonneg_right (abs_nonneg C)).trans
    (le_add_of_nonneg_right (norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem size_E (C s : ℝ) : ‖observedE k p u s‖ ≤ size k p u C s :=
  (le_add_of_nonneg_left (show 0 ≤ 1 + |C| by positivity)).trans (le_add_of_nonneg_right
    (norm_nonneg _))

theorem force_size {m q : Fin 6 → ℝ} (pm : ∀ i, 0 < m i) {C : ℝ} {D : Field}
    (w : ∀ s x, ‖D.val s x‖ ≤ C) (i : Fin 6) (s : ℝ) (x : Point) :
    ‖(Flight.force (m i) (q i) (E k p u) (B k p D u) s x).2‖ ≤ ‖q‖ * size k p u C s := by
  have l : ‖(B k p D u).val s x.1‖ ≤ ‖observedB k p u s‖ + C :=
    (norm_add_le (observedB k p u s x.1) (D.val s x.1)).trans
      (add_le_add ((observedB k p u s).norm_coe_le_norm _) (w _ _))
  rw [Flight.force, norm_smul]
  refine mul_le_mul (norm_le_pi_norm q i) ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    (norm_nonneg _)
  refine (add_le_add ((observedE k p u s).norm_coe_le_norm x.1)
    ((norm_cross_le (V (m i) x.2) _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (sublight (pm i) _).le).trans l))).trans ?_
  unfold size
  linarith [le_abs_self C]

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
