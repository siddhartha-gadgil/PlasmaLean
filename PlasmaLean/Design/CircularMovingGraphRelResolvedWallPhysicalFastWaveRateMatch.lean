/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveRatePrefix

/-! # Uniform quantitative matching across the rapid initial transient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Wave.Release
open Onset Onset.Relaxation WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
variable {t s C H : ℝ} {Y : ℝ → RelJump.Square}

theorem normalized_min (hu : η ∈ Ioc (0 : ℝ) 1) (p : 0 ≤ t)
    (g : 1 / η ^ 2 ≤ α 0 + α 2) :
    t * min t η ≤ η * scaleTime α t := by
  rw [scaleTime,mul_left_comm η]
  apply mul_le_mul_of_nonneg_left _ p
  rw [mul_min_of_nonneg _ _ hu.1.le,mul_one]
  refine le_min (min_le_right ..) ((min_le_left ..).trans ?_)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left p
  have v := (div_le_iff₀ (sq_pos_of_pos hu.1)).mp g
  have k : 0 ≤ α 0 + α 2 := (div_nonneg zero_le_one (sq_nonneg η)).trans g
  exact v.trans ((mul_le_mul_of_nonneg_left (show η ^ 2 ≤ η by
    nlinarith only [hu.1,hu.2]) k).trans_eq (mul_comm ..))

/-- At minimum charged rate H/η² the current integral is O(η).
The matched wave approximation has absolute remainder O(t min(t,η))
and relative remainder O(η) on the natural two-regime time scale. -/
theorem quantitative (h : Chamber d L hi) (f : Charged.Controlled d L hi) :
    ∃ H > (0 : ℝ), ∃ C > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
      (∫ t in (0 : ℝ)..10, ‖r.evolution.J t‖) ≤ C * η ∧
      ∀ t ∈ Icc (0 : ℝ) 10,
        ‖actual r t - composite d α t‖ ≤ C * t * min t η ∧
        ‖actual r t - composite d α t‖ ≤ C * η * scaleTime α t := by
  obtain ⟨H,q,B,p,y⟩ := current_ceiling h f
  obtain ⟨A,i,k⟩ := uniform_quadratic d h.room.le hi
  let D := max 1 (max H (b.Rₘ ^ 3))
  let C := max A (10 * B + 2 * layerCost d)
  have z : 0 < C := lt_max_of_lt_left i
  refine ⟨D,lt_max_of_lt_left zero_lt_one,C,z,?_⟩
  intro η u α a l K r
  have g (i : Fin 6) (m : i ≠ 5) (s : ℝ) (j : s ≤ D) :
      s / η ^ 2 ≤ α i := (div_le_div_of_nonneg_right j (sq_nonneg η)).trans (l i m)
  have n := y η u α a (fun i j => g i j H ((le_max_left ..).trans (le_max_right ..))) r
  have c : 10 * B + 2 * layerCost d ≤ C := le_max_right ..
  have w := layerCost_nonneg d
  constructor
  · refine (current_prefix r u.1 n (t:=10) (by norm_num)).trans ?_
    have e : η ^ 2 ≤ 2 * η := by nlinarith only [u.1,u.2]
    linarith only [mul_le_mul_of_nonneg_right e w, mul_le_mul_of_nonneg_right c u.1.le]
  intro t m
  suffices e : ‖actual r t - composite d α t‖ ≤ C * t * min t η by
    refine ⟨e,e.trans ?_⟩
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (normalized_min u m.1 ((g 0 (by norm_num) 1 (le_max_left ..)).trans
        (le_add_of_nonneg_right (a 2)))) z.le
  rcases le_total t η with v|v
  · rw [min_eq_left v]
    exact (k α a r t m).2.trans ((mul_le_mul_of_nonneg_right (show A ≤ C from le_max_left ..)
      (sq_nonneg t)).trans_eq (by ring))
  rw [min_eq_right v]
  exact (layer_rate u.1 m v a (fun i j => g i j (b.Rₘ ^ 3)
    ((le_max_right ..).trans (le_max_right ..))) r n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [p,c]) m.1) u.1.le)

end Fast.Wave.Release

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
