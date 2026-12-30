/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatActivity

/-! # Arbitrarily small absolute electric work per initial electron -/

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
open Distributed MeteredRun
open scoped Interval
open Conduction Planar.Kinetic MaxwellGroup Bath.Burn.Retain
namespace Pair

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d)

variable {δ : ℝ}

def Small (δ : ℝ) :=
  ∀ t ∈ Retain.I, Majorant (vesselSI v Λ) (fun z => ‖work r t z‖)
    (Withdrawal.scale * δ * electrons r.cells)

theorem floor (m : Report x y b.P Λ r.cells) : allowance v Λ ≤ electrons r.cells := by
  have i := (abs_le.mp m.launch).1
  unfold allowance at *
  have p := mul_pos light_pos d.length
  linarith only [i,core_pos v p,shell_nonneg v p]

/-- Width and comparison constant are held fixed. The same length
works for all chosen traces, all prefixes and all measured subvolumes. -/
theorem small (b : Family J x (chargeUnit ε) M 10) (L C : ℝ) (pd : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {w F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {W S₀ rate K} {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}
      {y : Zone v.a c 0.9}, Report x y b.P Λ r.cells → ExactFields r K →
        FieldsCompared d (C*Λ^2) → Small r δ := by
  have p := mul_pos scale_pos pd
  let k := multiplier b.P b.N L ε
  filter_upwards [budget_room v (k*C/(Withdrawal.scale*δ))] with Λ j w F hi W S₀ rate K d r y a h f t ht
  apply (work_majorant r h f ht).enlarge
  apply le_trans _ (mul_le_mul_of_nonneg_left (floor r a) p.le)
  rw [mul_comm (Withdrawal.scale*δ),← div_le_iff₀ p]
  exact le_trans (le_of_eq (by dsimp [k]; ring)) j

theorem Small.interval {r : Measurement d} (h : Small r δ) {s : ℝ}
    (hs : s ∈ Retain.I) (ht : t ∈ Retain.I) :
    |∫ u in s..t, workRate r u| ≤ Withdrawal.scale * δ * electrons r.cells * |t-s| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro a ia
  have j := uIcc_subset_Icc hs ht (uIoc_subset_uIcc ia)
  exact (norm_integral_le_integral_norm _).trans (h _ j).cost

theorem Small.prefix {r : Measurement d} (h : Small r δ) (ht : t ∈ Retain.I) :
    |electricalWork r t| ≤ Withdrawal.scale * δ * electrons r.cells * t := by
  have k := h.interval (show (0:ℝ) ∈ Retain.I by norm_num [Retain.I]) ht
  rwa [sub_zero,abs_of_nonneg ht.1] at k

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
