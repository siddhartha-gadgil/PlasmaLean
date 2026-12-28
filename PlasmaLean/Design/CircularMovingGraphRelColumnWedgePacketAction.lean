/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketRows

/-! # Uniform comparison of the actual and smoothed packet multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

namespace Family

variable (v : Family r α R)

theorem bound (n : ℕ) (p : 0 ≤ h) (q : h ≤ 1) (i : Fin 6) (z : Domain) :
    v.test n h i z ≤ 2 * v.test n 0 i z := by
  have a := (v.sandwich n p q i z).2
  have y := (v.sandwich n le_rfl zero_le_one i z).1
  have u := (v.weight n p q).nonneg i z
  linarith

theorem rate_le (n : ℕ) (i : Fin 6) (z : Domain) :
    Multiplier.collisionWeights α n i ‖z.2.2‖ ≤ 2 * v.test n 0 i z := by
  have y := (v.sandwich n le_rfl zero_le_one i z).1
  have u := (v.weight n le_rfl zero_le_one).nonneg i z
  linarith

theorem inactive_action {i : Fin 6} (u : ¬0 < α i) (n : ℕ) (h : ℝ) (z : Domain) :
    Remove.action (planar r i) (diffusive (angle i)) (v.test n h i) z = 0 ∧
      grad (v.test n h i) z = 0 := by
  rw [v.inactive n h u]
  have e (j : Fin 3) :
      AngleTest.curve (sliceP (fun _ : Domain => 1) z) j z.2.2 = fun _ => 1 := rfl
  simp [Remove.action,diffusive,grad,AngleTest.lap,e]

def totalAction (v : Family r α R) (i : Fin 6) : ℝ :=
  if p : 0 < α i then |2*(v.setup i p).cut.bound| else 0

theorem action_nonneg (i : Fin 6) : 0 ≤ v.totalAction i := by
  unfold totalAction
  split <;> positivity

theorem action_bound {n : ℕ} (p : 0 < h) (q : h ≤ Cone.cutoff n)
    (i : Fin 6) (z : Domain) (t : z.1 ∈ Icc 0 T)
    (u : |z.2.1 2| < z.1) (l : z.2.2 ≠ 0) (y : ‖z.2.2‖ ≤ R) :
    |Remove.action (planar r i) (diffusive (angle i)) (v.test n h i) z| ≤
      v.totalAction i * (2 * v.test n 0 i z) := by
  by_cases j : 0 < α i
  · rw [v.active n h j]
    have a := planar_m23 (v.setup i j) (Cone.cutoff_pos n) (Cone.cutoff_le n) p q z t u l y
    have b : w (Cone.cutoff n) ‖z.2.2‖ ≤ 2 * v.test n 0 i z := by
      have d := v.rate_le n i z
      simp only [Multiplier.collisionWeights,j,ite_true] at d
      exact d
    exact a.trans (mul_le_mul (by simpa [totalAction,j] using le_abs_self (2 * (v.setup i j).cut.bound)) b
      (Compensated.wp _ _) (v.action_nonneg i))
  · rw [(v.inactive_action j n h z).1,abs_zero]
    exact mul_nonneg (v.action_nonneg i)
      (mul_nonneg (by norm_num) ((v.weight n le_rfl zero_le_one).nonneg _ _))

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
