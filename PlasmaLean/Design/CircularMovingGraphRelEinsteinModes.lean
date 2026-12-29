/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSpectrum

/-! # Photon energy in a finite Rayleigh–Jeans band -/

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

/-- Vacuum density of modes with two polarizations per initial
electron per hertz. We keep the light speed and core number density
in SI units. Dispersion and polarization-dependent cutoffs in a
magnetized plasma are outside this prescription. -/
def modeDensity (ν : ℝ) := (8 * π / (SI.light^3 * 10^20)) * ν^2

def stock (θ : ℝ → ℝ) := ∫ ν, modeDensity ν * θ ν

def modes (L H : ℝ) := (8 * π / (3 * SI.light^3 * 10^20)) * (H^3-L^3)

variable {L H T : ℝ}

theorem modes_pos (n : 0 ≤ L) (p : L < H) : 0 < modes L H := by
  have v : 0 < H^3-L^3 := sub_pos.mpr (by gcongr)
  have j := light_pos
  unfold modes
  positivity

theorem modes_integral (p : L ≤ H) :
    (∫ ν in Ioc L H, modeDensity ν) = modes L H := by
  rw [← intervalIntegral.integral_of_le p]
  unfold modeDensity modes
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem incident_stock (p : L ≤ H) (T : ℝ) :
    stock (incident L H T) = modes L H * T := by
  have f (ν : ℝ) : modeDensity ν * incident L H T ν =
      (Ioc L H).indicator (fun s => modeDensity s * T) ν := by
    by_cases h : ν ∈ Ioc L H <;> simp [incident,h]
  unfold stock
  simp_rw [f]
  rw [integral_indicator measurableSet_Ioc,integral_mul_const,modes_integral p]

/-- The energy-normalized coefficient at prescribed frequency limits.
The numerator has dimensions of inverse seconds. -/
def opacity (R L H : ℝ) := R / modes L H

theorem partition (n : 0 ≤ L) (p : L < H) (R T : ℝ) :
    opacity R L H * stock (incident L H T) = T * R := by
  rw [opacity,incident_stock p.le,← mul_assoc,div_mul_cancel₀ _ (modes_pos n p).ne',mul_comm]

theorem unique_opacity (n : 0 ≤ L) (p : L < H) {R a : ℝ} (u : 0 < T)
    (h : a * stock (incident L H T) = T * R) : a = opacity R L H := by
  apply mul_right_cancel₀ (show stock (incident L H T) ≠ 0 by
    rw [incident_stock p.le]; exact (mul_pos (modes_pos n p) u).ne')
  exact h.trans (partition n p _ _).symm

/-- Two spectra of the incident photons can have the same total
energy and cover the same emitting lines, yet differ by a factor of
eight in the heating response. -/
theorem equal_stock (p : 0 < H) (T : ℝ) :
    stock (incident 0 H T) = stock (incident 0 (2*H) (T/8)) := by
  rw [incident_stock p.le,incident_stock (by positivity)]
  unfold modes
  ring

theorem Band.widen {S : ℝ → Measure ℝ} (s : Band 0 H S) (p : 0 < H) :
    Band 0 (2*H) S := by
  refine ⟨s.probability,fun k h => (s.support k h).mono ?_⟩
  exact fun _ w => ⟨w.1,w.2.trans (by linarith)⟩

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
