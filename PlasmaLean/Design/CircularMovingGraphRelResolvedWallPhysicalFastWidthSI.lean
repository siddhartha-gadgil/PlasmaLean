/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthJump
public import PlasmaLean.Design.CircularMovingGraphRelGyroPower

/-! # Jump obstruction in metres -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open Onset.Sensor Forms Contract Burn Cuts Mild.Pulse.Spatial

theorem charge_scale : 0.000746 < 127 * SI.light / (4 * chargeUnit Gyro.epsVac) ∧
    127 * SI.light / (4 * chargeUnit Gyro.epsVac) < 0.000747 := by
  have p : 0 < Gyro.epsVac := by norm_num [Gyro.epsVac]
  have c := charge_pos p
  have l := light_pos
  have k : 0 < Fusion.keV := by norm_num [Fusion.keV]
  have t := electric_pos p
  have a : electricUnit Gyro.epsVac ^ 2 = 10^20 * Fusion.keV / Gyro.epsVac :=
    Real.sq_sqrt (by positivity)
  have e : (127 * SI.light / (4 * chargeUnit Gyro.epsVac))^2 =
      127^2 * Fusion.keV * Gyro.epsVac / (16 * (1.602176634e-19)^2 * 10^20) := by
    unfold chargeUnit
    simp only [div_pow,mul_pow,a]
    field_simp
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [e]
    norm_num [Gyro.epsVac,Fusion.keV]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [e]
    norm_num [Gyro.epsVac,Fusion.keV]

def jumpSI (v : Device τ β) (p : Plane) :=
  0.000746 * ‖sheet v p‖ / (28.8 + ‖sheet v p‖^2 / 8)

/-- Bounds for the obstruction itself. The second inequality does not give
a sufficient width for launching the plasma. -/
theorem obstruction_si (v : Device τ β) (p : Plane) :
    jumpSI v p < SI.light * obstruction v (chargeUnit Gyro.epsVac) p ∧
    SI.light * obstruction v (chargeUnit Gyro.epsVac) p < 0.000197 := by
  have d := norm_pos_iff.mpr (sheet_nonzero v p)
  rw [obstruction,show SI.light * (127 * ‖sheet v p‖ /
      (4 * chargeUnit Gyro.epsVac * (28.8 + ‖sheet v p‖^2 / 8))) =
      (127 * SI.light / (4 * chargeUnit Gyro.epsVac)) * ‖sheet v p‖ /
      (28.8 + ‖sheet v p‖^2 / 8) from by rw [← div_div]; ring]
  constructor
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right charge_scale.1 d) (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  refine (mul_lt_mul_of_pos_right charge_scale.2 d).trans_le ?_
  nlinarith only [sq_nonneg (197 * ‖sheet v p‖ - 2988)]

theorem jump_loaded (J : Gaps u) (m : 0 ≤ M) (p : Plane) :
    ∃ δ > (0:ℝ), ∀ {w Λ : ℝ}, w/Λ ≤ δ →
    ∀ {c : ℝ} {x : Zone v.a c 1} {b : Family J x (chargeUnit Gyro.epsVac) M 10}
      {W : Set Space} {D : ℝ → Ray.MatrixField},
      Loaded b W D w Λ → jumpSI v p < SI.light*w := by
  have d := norm_pos_iff.mpr (sheet_nonzero v p)
  have l := light_pos
  obtain ⟨δ,h,f⟩ := jump_barrier J (charge_pos (ε:=Gyro.epsVac) (by norm_num [Gyro.epsVac]))
    m p (a:=jumpSI v p / SI.light) (by unfold jumpSI; positivity)
    ((div_lt_iff₀' l).mpr (obstruction_si v p).1)
  refine ⟨δ,h,?_⟩
  intro w Λ i c x b W D z
  exact (div_lt_iff₀' l).mp (f i z)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
