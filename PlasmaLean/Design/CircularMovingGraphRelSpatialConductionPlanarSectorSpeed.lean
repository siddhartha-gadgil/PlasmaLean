/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMeter

/-! # The normal relativistic conduction moment with a smooth cap -/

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

def normalSpeed (L : ℝ) (i : Fin 6) (p : Space) :=
  (capBump L p * capBump L ((Perturb.flip 2) p)) * V (masses i) p 2

theorem normalSpeed_smooth (L : ℝ) (i : Fin 6) : ContDiff ℝ ∞ (normalSpeed L i) :=
  ((capBump L).contDiff.mul ((capBump L).contDiff.comp (Perturb.flip 2).contDiff)).mul ((contDiff_piLp 2).mp (V_smooth (masses_pos i)) 2)

theorem normalSpeed_compact (L : ℝ) (i : Fin 6) : HasCompactSupport (normalSpeed L i) :=
  (capBump L).hasCompactSupport.mul_right.mul_right

theorem normalSpeed_odd (L : ℝ) (i : Fin 6) (p : Space) :
    normalSpeed L i ((Perturb.flip 2) p) = -normalSpeed L i p := by
  have k : (Perturb.flip 2) ((Perturb.flip 2) p) = p := by
    ext i
    fin_cases i <;> simp [Perturb.flip_apply]
  have j : V (masses i) (Perturb.flip 2 p) 2 = -V (masses i) p 2 := by
    simp [V,Collision.H,Perturb.flip_apply]
  rw [normalSpeed,normalSpeed,k,j,mul_neg,mul_comm (capBump L ((Perturb.flip 2) p))]

theorem normalSpeed_local {p : Space} (hp : p ∈ closedBall 0 L) (i : Fin 6) :
    normalSpeed L i =ᶠ[𝓝 p] (fun x => V (masses i) x 2) := by
  have h : p ∈ ball (0:Space) (capBump L).rIn := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt ((mem_closedBall_zero_iff.mp hp).trans (le_abs_self _))
      (lt_add_one _)
  filter_upwards [isOpen_ball.mem_nhds h] with q hq
  have hr : (Perturb.flip 2) q ∈ ball (0:Space) (capBump L).rIn := by simpa using hq
  rw [normalSpeed,(capBump L).one_of_mem_closedBall (ball_subset_closedBall hq),
    (capBump L).one_of_mem_closedBall (ball_subset_closedBall hr),one_mul,one_mul]

def normalInput (L : ℝ) (i : Fin 6) := place i (normalSpeed L i)

theorem normal_current_cell {u : Cell} (s : Kinetic.Supported L u) (e : ℝ) :
    Kinetic.flowAt e u 2 = ∑ i, charges e i * integralTest (normalInput L i) u := by
  let w (y : Species.Momentum) := Kinetic.velocity y 2 * Kinetic.chargeTest e y
  have c : Continuous w := continuous_prod_of_discrete_left.mpr fun i =>
    ((PiLp.continuous_apply 2 _ 2).comp (V_smooth (masses_pos i)).continuous).mul continuous_const
  have j : Integrable (fun y => u y * w y) Species.μ := by
    apply (memLp_one_iff_integrable.mp (Lp.memLp u)).mul_bdd c.aestronglyMeasurable (c:=‖charges e‖)
    filter_upwards with y
    unfold w
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((PiLp.norm_apply_le _ _).trans (V_bound (masses_pos y.1) y.2))).trans
      (norm_le_pi_norm (charges e) y.1)
  rw [← Kinetic.current_coord]
  change (∫ y, u y * w y ∂Species.μ) = _
  unfold Species.μ at j ⊢
  rw [integral_prod _ j,integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [normalInput,test_place,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [species_ae s i] with p hp
  by_cases k : p ∈ closedBall (0:Space) L
  · simp only [w,Kinetic.velocity,Kinetic.chargeTest,(normalSpeed_local k i).eq_of_nhds]
    ring
  simp [hp k]

theorem normal_current_phase {g : Densities} (b : PhaseBox C g) (e L : ℝ) (z : ℝ × ℝ) :
    Kinetic.current e L g z 2 = ∑ i, charges e i * integralTest (normalInput L i) (cellsOf L g z) := by
  apply normal_current_cell
  filter_upwards [b.data z L] with y hy n
  rw [hy,crop,indicator_of_notMem (show y ∉ allSlots L from fun w => n w.2)]

/-- Current integrated over the open, moving light cone at the given
time. This is a raw section of the current of the self-consistent model. -/
def normalSignal (e L : ℝ) (g : Densities) (t : ℝ) :=
  ∫ x in Ioo (-t) t, Kinetic.current e L g (t,x) 2


end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
