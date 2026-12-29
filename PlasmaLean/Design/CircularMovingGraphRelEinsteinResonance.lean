/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinModes

/-! # A parameter-free frequency interval for the fundamental resonance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

/-!
We test the vacuum fundamental resonance
ν (m + k - p∥ cos θ) = ν_B m, in keV momentum coordinates.
For the usual resonance condition see e.g. arXiv:1607.01051,
appendix A1. This test assigns the full classical power to the
fundamental. Higher harmonics and plasma dispersion can change the
occupied modes and are not controlled by this approximation.
-/

/-- Cold electron cyclotron frequency in Hz per tesla. -/
def gyroHz := |SI.charge 2| * SI.light^2 / (2 * π * mass * Fusion.keV)

def momentumAt (k : ℝ) := √(k*(2*mass+k))

/-- The largest factor γ(1+β) allowed by the kinetic energy cutoff. -/
def doppler := (mass+55+momentumAt 55)/mass

/-- Lower and upper occupied frequencies of a common band. The
inputs are the minimum and maximum squared field strengths in tesla. -/
def lowEdge (m : ℝ) := gyroHz * √m / doppler
def highEdge (M : ℝ) := gyroHz * √M * doppler

theorem gyro_range : gyroHz ∈ Icc (27.9e9:ℝ) 28.1e9 := by
  have a : 510 ≤ mass := mass_bounds.1.le
  have b : mass ≤ 511 := mass_bounds.2.1.le
  have m := mass_pos
  have c := pi_gt_d2.le
  have d := pi_lt_d2.le
  have e : |SI.charge 2| = 1.602176634e-19 := by norm_num [SI.charge]
  rw [gyroHz,e,SI.light,Fusion.keV]
  constructor
  · have g : π*mass ≤ 3.15*511 := mul_le_mul d b m.le (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    linarith only [g]
  have g : 3.14*510 ≤ π*mass := mul_le_mul c a (by norm_num) pi_pos.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [g]

theorem gyro_pos : 0 < gyroHz := lt_of_lt_of_le (by norm_num) gyro_range.1

theorem doppler_range : doppler ∈ Icc (1.57:ℝ) 1.59 := by
  have l : 510 ≤ mass := mass_bounds.1.le
  have u : mass ≤ 511 := mass_bounds.2.1.le
  have a : 243 ≤ momentumAt 55 :=
    le_sqrt_of_sq_le (by linarith only [l])
  have b : momentumAt 55 ≤ 244 := by
    rw [momentumAt,sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [u]⟩
  rw [doppler,mem_Icc,le_div_iff₀ mass_pos,div_le_iff₀ mass_pos]
  exact ⟨by linarith only [a,u],by linarith only [l,b]⟩

theorem doppler_gt : 1 < doppler := lt_of_lt_of_le (by norm_num) doppler_range.1

theorem doppler_pos : 0 < doppler := zero_lt_one.trans doppler_gt

theorem edges {m M : ℝ} (a : 0 < m) (b : m ≤ M) :
    0 < lowEdge m ∧ lowEdge m < highEdge M := by
  have p := gyro_pos
  have d := doppler_pos
  have q : 0 < gyroHz * √m := by positivity
  refine ⟨div_pos q d,?_⟩
  rw [lowEdge,highEdge,div_lt_iff₀ d]
  have y : gyroHz * √m ≤ gyroHz * √M := by gcongr
  exact y.trans_lt ((lt_mul_of_one_lt_right (q.trans_le y) doppler_gt).trans
    (lt_mul_of_one_lt_right (mul_pos (q.trans_le y) d) doppler_gt))

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
