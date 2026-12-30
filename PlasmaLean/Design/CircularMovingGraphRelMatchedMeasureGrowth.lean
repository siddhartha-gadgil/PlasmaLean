/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureInitial

/-! # Separating regularization error from initial launch error in the cone bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}

open Departure
/-- Amplification independent of the radius of regularization, position,
size of the spatial device, initial distribution and width. -/
def amplification (q : Fin 6 → ℝ) (A C K L : ℝ) :=
  (1 + |2*A^2*flowCost q L|) * Real.exp ((1+K+C*A^2*(2*flowCost q L))*A)

theorem amplification_pos (q : Fin 6 → ℝ) (A C K L : ℝ) :
    0 < amplification q A C K L :=
  mul_pos (by positivity) (Real.exp_pos _)

theorem fixed_amplification (q : Fin 6 → ℝ) (A B C J K L ε : ℝ) {z U : ℝ}
    (n : 0 ≤ z) (m : z ≤ U) :
    Departure.ceilingRhs q A B C J K L ε z 0 ≤
      Departure.ceilingRhs q A B C J K L ε 0 0 + amplification q A C K L * U := by
  let V := Real.exp ((1+K+C*A^2*(2*flowCost q L))*A)
  have v : 0 ≤ V := (Real.exp_pos _).le
  have i := mul_le_mul_of_nonneg_left m (amplification_pos q A C K L).le
  refine le_trans ?_ (add_le_add_right i _)
  unfold Departure.ceilingRhs
  apply max_le
  · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    have a : V ≤ amplification q A C K L :=
      le_mul_of_one_le_left v (le_add_of_nonneg_right (abs_nonneg _))
    rw [show Departure.phaseRhs q A B C J K L ε z 0 = Departure.phaseRhs q A B C J K L ε 0 0 + V*z
        by unfold Departure.phaseRhs V; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right a n) _
  apply le_trans _ (add_le_add_left (le_max_right _ _) _)
  have b : 2*A^2*flowCost q L * V ≤ amplification q A C K L :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) v
  rw [show Departure.stateRhs q A B C J K L ε z 0 =
      Departure.stateRhs q A B C J K L ε 0 0 + (2*A^2*flowCost q L*V)*z
      by unfold Departure.stateRhs Departure.phaseRhs V; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right b n) _

theorem zero_rim (q : Fin 6 → ℝ) (A B C J K L : ℝ) {ε : ℕ → ℝ}
    (e : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => Departure.ceilingRhs q A B C J K L (ε n) 0 0) atTop (𝓝 0) :=
  Departure.ceilingRhs_limit q A B C J K L e tendsto_const_nhds tendsto_const_nhds

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
