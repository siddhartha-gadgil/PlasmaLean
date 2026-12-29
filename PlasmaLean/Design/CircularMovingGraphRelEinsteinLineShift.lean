/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRadialBound

/-! # Uniform frequency change of variables at fixed axial momentum -/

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
Classical vacuum harmonic resonance, following Marcowith and Malzac
(2003), equations (1)–(3), https://arxiv.org/abs/astro-ph/0309107.
We hold the *axial momentum* fixed when changing energy, not the
pitch angle. The frequency is consequently strictly decreasing for
every observer direction, including perpendicular observation.
-/

namespace Doppler

/-- First coordinate is the harmonic multiplier (relaxed to real
values ≥1), second is axial momentum times the observer cosine. -/
abbrev Shift := ℝ × ℝ
def allowed (s : Shift) := 1 ≤ s.1 ∧ |s.2| ≤ 244
def denom (s : Shift) (k : ℝ) := mass + k - s.2
def freq (s : Shift) (k : ℝ) := s.1 * gyroHz * mass / denom s k
def jac (s : Shift) (k : ℝ) := s.1 * gyroHz * mass / (denom s k)^2

variable {s : Shift} {k : ℝ}

theorem admissible {n w : ℝ} (p : 1 ≤ n) (h : k ∈ Icc (0:ℝ) 55)
    (u : |w| ≤ momentumAt k) : allowed (n,w) := by
  have m : mass < 511 := mass_bounds.2.1
  have v := mass_pos
  refine ⟨p,u.trans ?_⟩
  rw [momentumAt,Real.sqrt_le_iff]
  have j := mul_le_mul h.2 (show 2*mass+k ≤ 2*511+55 by linarith only [m,h.2])
    (add_nonneg (by positivity) h.1) (by norm_num)
  exact ⟨by norm_num,le_trans j (by norm_num)⟩

theorem denominator (a : allowed s) (h : k ∈ Icc (0:ℝ) 55) :
    denom s k ∈ Ioc (0:ℝ) 810 := by
  have l : 510 < mass := mass_bounds.1
  have m : mass < 511 := mass_bounds.2.1
  unfold denom
  exact ⟨by linarith only [l,h.1,(abs_le.mp a.2).2],
    by linarith only [m,h.2,(abs_le.mp a.2).1]⟩

theorem change (a : allowed s) (h : k ∈ Icc (0:ℝ) 55) :
    HasDerivAt (freq s) (-jac s k) k := by
  have e := ((hasDerivAt_id' k).const_add mass).sub_const s.2
  have p := (denominator a h).1
  convert (hasDerivAt_const k (s.1*gyroHz*mass)).div e p.ne' using 1
  · rfl
  unfold jac denom
  ring

theorem bounds (a : allowed s) (h : k ∈ Icc (0:ℝ) 55) :
    1.75e10 ≤ freq s k ∧ 2e7 ≤ jac s k := by
  have l : 510 ≤ mass := mass_bounds.1.le
  have b := mul_le_mul (mul_le_mul a.1 gyro_range.1 (by norm_num)
    (zero_le_one.trans a.1)) l (by norm_num) (mul_nonneg (zero_le_one.trans a.1) gyro_pos.le)
  have j := denominator a h
  rw [freq,jac,le_div_iff₀ j.1,le_div_iff₀ (sq_pos_of_pos j.1)]
  exact ⟨by linarith only [b,j.2],by linarith only [b,pow_le_pow_left₀ j.1.le j.2 2]⟩

theorem density {ν : ℝ} (p : 1.75e10 ≤ ν) : 2.5e-24 ≤ modeDensity ν := by
  have a := Real.pi_gt_d2.le
  unfold modeDensity
  refine le_trans (b:=8*3.14/(SI.light^3 * 10^20) * (1.75e10)^2) (by norm_num [SI.light]) ?_
  have := light_pos
  gcongr

theorem jacobian (a : allowed s) (h : k ∈ Icc (0:ℝ) 55) :
    5e-17 ≤ modeDensity (freq s k) * jac s k := by
  obtain ⟨f,j⟩ := bounds a h
  have d := density f
  exact le_trans (by norm_num) (mul_le_mul d j (by norm_num) (le_trans (by norm_num) d))

end Doppler

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
