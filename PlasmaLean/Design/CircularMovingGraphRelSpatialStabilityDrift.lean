/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityControlled

/-! # A uniform directed-moment estimate without velocity symmetry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract Cuts Rel.Transfer
variable {a : Rel.Kernel.Preparation} {c n t : ℝ} {x : Rel.Kernel.Zone a c n}
    {P : Parameters} {u : ℝ → Space → Cell}
    {W : Set Space} {σ : SI.System W} {z : Space}

open SI.System

/-- Smallness of the full cell discrepancy controls the first moment
in every direction. Only the comparison population is isotropic. -/
theorem drift_error (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (x : Rel.Kernel.Zone a c n) (i : Fin 4) (z : Space) :
    ‖σ.meter.j i t z‖ ≤ 10^20*maxSpeed*‖Operation.restore u t z - (inventory x).cell t‖ := by
  have := population_finite x ht i
  have := physical_finite th i t z
  let w := σ.meter.j i t z
  have b (p : Space) : |⟪w,velocity i p⟫| ≤ ‖w‖*maxSpeed :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (speed i p) (norm_nonneg _))
  have d := weight_error (φ:=fun p => ⟪w,velocity i p⟫) th ht x i
    (continuous_const.inner (velocity_cont i)).measurable b z
  have e : (∫ p, velocity i p ∂SI.population x ht i) = 0 := by
    unfold velocity
    rw [integral_smul,SI.pop_flux,smul_zero]
  rw [integral_inner (velocity_int i),integral_inner (velocity_int i),e,inner_zero_right,
    mul_zero,sub_zero,← j_eq σ,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at d
  by_cases hz : w = 0
  · rw [show σ.meter.j i t z = 0 from hz,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) speed_pos) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  change ‖w‖*‖w‖ ≤ ‖w‖*_
  rw [← sq]
  exact d.trans_eq (by ring)

/-- The norms of the three *normalized* profile observations have
one Lipschitz constant independent of the pressure zone and time. -/
def profileCost := max (1:ℝ) (max
  (‖Real.sqrt (2/(3*Fusion.keV)) / 10^20‖ * (10^20*maxSpeed))
  (‖2/(3*Fusion.keV) / 10^20‖ * (10^20*maxSpeed^2)))

theorem profileCost_pos : 0 < profileCost := lt_max_of_lt_left zero_lt_one

theorem profile_point (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (x : Rel.Kernel.Zone a c n) (i : PulseSpecies) (z : Space) :
    let m := σ.meter.profile t i
    let d := profileCost*‖Operation.restore u t z - (inventory x).cell t‖
    ‖m.n z - n*x.number i t‖ ≤ d ∧ ‖m.j z - 0‖ ≤ d ∧
      ‖m.e z - n*x.number i t*x.temperature i t‖ ≤ d := by
  have p := Burn.Operating.joule
  have k := number_error th ht x i z
  have b := raw_error th ht x (position i) z
  dsimp only [Thermal.profile]
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [Real.norm_eq_abs,abs_le,one_mul]
    change _ ≤ (σ.u (position i)).number t z/10^20 - _ ∧
      (σ.u (position i)).number t z/10^20 - _ ≤ _
    constructor <;> linarith only [(abs_le.mp k).1,(abs_le.mp k).2]
  · rw [sub_zero,norm_smul]
    refine (mul_le_mul_of_nonneg_left (drift_error th ht x (position i) z)
      (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (norm_nonneg _)
  rw [mul_assoc n,← SI.pop_temp x ht i]
  have h : n*(2/3*SI.vel x t (position i)) =
      2/(3*Fusion.keV)/10^20*(10^20*n*(Fusion.keV*SI.vel x t (position i))) := by
    field_simp
  rw [h,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) (norm_nonneg _)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
