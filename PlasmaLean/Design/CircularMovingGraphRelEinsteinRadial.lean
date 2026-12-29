/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinCubic

/-! # A one-dimensional response integral for the measured radial law -/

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

namespace Radial
open scoped ContDiff

/-- Radius and kinetic energy are in the measured keV convention. -/
def energy (r : ℝ) := √(mass^2+r^2)
def kinetic (r : ℝ) := energy r - mass
def edge := momentumAt 55
def unit : Space := EuclideanSpace.single 0 1

theorem unit_norm : ‖unit‖ = 1 := by simp [unit]

theorem energy_pos (r : ℝ) : 0 < energy r := by
  have := mass_pos
  unfold energy
  positivity

theorem energy_sq (r : ℝ) : energy r ^ 2 = mass^2+r^2 :=
  Real.sq_sqrt (by positivity)

theorem smooth : ContDiff ℝ 1 energy := by
  have := mass_pos
  unfold energy
  apply ContDiff.sqrt (by fun_prop)
  intro r
  positivity

theorem derivative (r : ℝ) : HasDerivAt kinetic (r / energy r) r := by
  have := mass_pos
  have j := ((hasDerivAt_id' r).pow 2).const_add (mass^2)
  have ne : mass^2 + ((fun x : ℝ => x) ^ 2) r ≠ 0 := by
    change mass^2 + r^2 ≠ 0
    positivity
  convert (j.sqrt ne).sub_const mass using 1
  · rfl
  simp only [energy,Pi.pow_apply,Nat.cast_ofNat]
  ring

theorem at_zero : kinetic 0 = 0 := by
  simp [kinetic,energy,Real.sqrt_sq mass_pos.le]

theorem edge_pos : 0 < edge := by
  have := mass_pos
  unfold edge momentumAt
  positivity

theorem at_edge : kinetic edge = 55 := by
  have := mass_pos
  unfold kinetic energy edge momentumAt
  rw [Real.sq_sqrt (by positivity),show mass^2+55*(2*mass+55) = (mass+55)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem increasing : StrictMonoOn kinetic (Ici 0) := by
  intro x hx y hy h
  have f : x^2 < y^2 := pow_lt_pow_left₀ h hx (by decide)
  exact sub_lt_sub_right (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right f (mass^2))) mass

theorem between {r : ℝ} (h : r ∈ Ioo 0 edge) : kinetic r ∈ Ioo 0 55 :=
  ⟨at_zero.symm.trans_lt (increasing le_rfl h.1.le h.1),
    (increasing h.1.le edge_pos.le h.2).trans_eq at_edge⟩

theorem shell (v : Space) : kinetic ‖v‖ = shellK mass v := rfl

variable {cap : ℝ} (p : Profile mass cap)
def line (r : ℝ) := p.density (r • unit)

theorem radial (v : Space) : line p ‖v‖ = p.density v := by
  apply p.window.radial
  rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)]

theorem line_smooth : ContDiff ℝ 1 (line p) :=
  (p.window.smooth.of_le (by simp)).comp (by fun_prop)

theorem vanishes (a : cap ≤ 55) {r : ℝ} (h : edge ≤ r) : line p r = 0 := by
  apply p.window.cutoff
  rw [← shell,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (edge_pos.le.trans h)]
  exact (a.trans_eq at_edge.symm).trans (increasing.monotoneOn edge_pos.le (edge_pos.le.trans h) h)

def area := 3 * volume.real (Metric.ball (0:Space) 1)

theorem radial_integral (a : cap ≤ 55) (f : ℝ → ℝ) :
    p.mean f = area * ∫ r in (0:ℝ)..edge, line p r * (r^2 * f (kinetic r)) := by
  let g (r : ℝ) := line p r * f (kinetic r)
  have eq : p.mean f = ∫ v : Space, g ‖v‖ := by
    unfold Profile.mean g
    simp_rw [radial,shell]
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [eq,integral_fun_norm_addHaar volume g,intervalIntegral.integral_of_le edge_pos.le]
  simp only [dim,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,area]
  rw [← mul_assoc]
  congr 1
  let j (r : ℝ) := r^2 * g r
  have z : (∫ r in Ioc 0 edge, j r) = ∫ r in Ioi 0, j r := by
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases h : edge ≤ r
    · simp [Set.indicator,j,g,vanishes p a h]
    simp [Set.indicator,show r ≤ edge from (not_le.mp h).le]
  rw [← show (∫ r in Ioc 0 edge, r^2*g r) = ∫ r in Ioi 0, r^2*g r from z]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  unfold g
  ring

end Radial

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
