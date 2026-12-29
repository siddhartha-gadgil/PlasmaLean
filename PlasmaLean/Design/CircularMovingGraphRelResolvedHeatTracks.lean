/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatUnits

/-! # A common error threshold on every subinterval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

/-- At a fixed area coefficient, every sufficiently large scale meets
the withdrawal estimates per initial electron. -/
theorem budget_room (v : Device τ β) (C : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, SI.light^3 * (C * Λ^2) ≤ allowance v Λ := by
  have p := mul_pos (by norm_num : (0:ℝ) < 0.000001) (core_pos v light_pos)
  filter_upwards [eventually_ge_atTop ((SI.light^3 * C) / (0.000001 * coreMass v SI.light)),
    eventually_gt_atTop (0:ℝ)] with Λ e l
  have t := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp e) (sq_nonneg Λ)
  have k := shell_nonneg v (mul_pos light_pos l)
  unfold allowance
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k) (by norm_num))
  unfold coreMass at *
  linarith only [t]

def Follows (v : Device τ β) (Λ : ℝ) (U : ℝ → Space → Cell)
    (f : Cell → ℝ) (X Y : ℝ → ℝ) :=
  Withdrawal.Tracks (coreMass v (SI.light*Λ)) (shellMass v (SI.light*Λ)) (allowance v Λ)
    (cumulative U f univ) X Y

include g in
theorem channel (C : ℝ) {f : Cell → ℝ}
    (m : Operation.Meter b₀.P (b₀.P.A+10*b₀.N) L A f)
    (l : Controlled b₀.P (gate b₀ hi) L f)
    {X Y : ℝ → ℝ} (cx : ContinuousOn X Retain.I) (cy : ContinuousOn Y Retain.I)
    (ix : ∀ t ∈ Retain.I, f ((inventory x).cell t) = X t)
    (iy : ∀ t ∈ Retain.I, f ((inventory y).cell t) = 0.9*Y t) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {w W S₀ rate}
      (d : BalancedPulse b₀ W S₀ w Λ L F hi rate) {U}, Trace d.profile d.evolution U →
      Compared U x y Λ (C*Λ^2) →
        Follows v Λ U f (fun t => ∫ s in (0:ℝ)..t, X s) (fun t => ∫ s in (0:ℝ)..t, Y s) := by

  obtain ⟨K,_,h⟩ := l.compare m g
  filter_upwards [budget_room v (K*C)] with Λ j w W S₀ rate d U tr e
  unfold Follows cumulative
  simp only [setIntegral_univ]
  apply tracks_primitive (rateSum_int d tr m) cx cy
  intro t ht
  rw [mul_assoc K] at j
  exact (compare_sum d.length m.vacuum (ix t ht) (iy t ht) (h d tr e t ht)).trans j

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
