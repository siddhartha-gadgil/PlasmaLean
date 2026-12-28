/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarLimit

/-! # The leading nonlinear Lorentz coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ} {α ε : ℝ}

variable {X Y : Space}

theorem at_unit (l : Seed (charges e)) (left : Bool) (X Y : Space) (ph : 0 ≤ h) :
    seedImpulse l left X Y h = h^2 * seedImpulse l left X Y 1 := by
  rw [seedImpulse,seedImpulse,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [beam_time (masses_pos i) ph,beam_time (masses_pos i) zero_le_one]
  ring

theorem price_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3)
    (pz : 0 < Z) (X Y : Space) :
    Tendsto (fun h : ℝ => price r.C e L h X Y (linePhase r.b r.g) (ballistic l r₀) / h^2)
      (𝓝[>] 0) (𝓝 0) := by
  simp_rw [price,Finset.sum_div]
  have lim (i : Fin 6) :
      Tendsto (fun h : ℝ => (charges e i)^2 * (cubicCost r.C e L (masses i) * h^3 +
        fanCost (masses i) X Y * phaseError (linePhase r.b r.g) (ballistic l r₀) i h L) / h^2)
        (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨α,pa,rate⟩ := law i
    have v := strong_limit r a b rate pa r.pt pz
    have u := (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (tendsto_id (α:=ℝ) (x:=𝓝 0)))
    have w := ((u.const_mul (cubicCost r.C e L (masses i))).add
      (v.const_mul (fanCost (masses i) X Y))).const_mul ((charges e i)^2)
    simp only [mul_zero,add_zero] at w
    apply w.congr'
    filter_upwards [self_mem_nhdsWithin] with h ph
    change 0 < h at ph
    simp only [id_eq]
    field_simp
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => lim i)

/-- The full electromagnetic part of the nonlinear planar impulse
has the frozen coefficient. This separates Lorentz forcing from the
other source moments in the transverse current equation. -/
theorem force_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3)
    (pz : 0 < Z) (step : ∀ x, H x = if x < 0 then X else Y) :
    Tendsto (fun h : ℝ => forceTotal e L h H (linePhase r.b r.g) / h^2)
      (𝓝[>] 0) (𝓝 (seedImpulse l true X Y 1 + seedImpulse r₀ false X Y 1)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (price_limit r a b law pz X Y) (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin] with h ph
  change 0 < h at ph
  have u := column_error r step pz ph.le
  dsimp only at u
  rw [at_unit l true X Y ph.le,at_unit r₀ false X Y ph.le,← mul_add] at u
  rw [Real.norm_eq_abs,div_sub' (sq_pos_of_pos ph).ne',abs_div,
    abs_of_pos (sq_pos_of_pos ph)]
  exact div_le_div_of_nonneg_right u (sq_nonneg _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
