/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupRadial
public import PlasmaLean.Design.CircularMovingGraphRelStationaryEnergy

/-! # The kinetic energy of all three occupied launch channels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup


variable {a : Preparation} {c d l N : ℝ}

/-- Normalizing D and T separately contributes the factor two.
It cancels the half weight of each fuel. -/
theorem baseline (z : Zone a c d) :
    (1/2 : ℝ) * (∫ u, shellK (calibrated z).D.mass u ∂(calibrated z).D.law) +
    1/2 * (∫ u, shellK (calibrated z).T.mass u ∂(calibrated z).T.law) +
    (∫ u, shellK (calibrated z).E.mass u ∂(calibrated z).E.law) = z.thermal 0 := by
  have j : z.slow 0 = 0 := by
    have h : z.control.ash 0 = 0 := by
      change z.s.burn 0 - z.s.fast 0 = 0
      rw [z.s.zb,z.s.zf,sub_zero]
    rw [Zone.slow,h,ENNReal.ofReal_zero,zero_smul]
  have b := z.thermal_moment (t:=0) (by norm_num)
  rw [j,integral_zero_measure,add_zero] at b
  simp only [calibrated,normalize,integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),ENNReal.toReal_ofReal zero_le_one,
    smul_eq_mul,one_mul]
  rw [← b]
  ring_nf
  rfl

theorem three (z : Zone a c d) (hl : l ∈ Ioc (0:ℝ) 1) (hN : 0 ≤ N)
    (aD aE : Space) (r : Slots → ℝ) (b : Slots → Space) :
    let f := (calibrated z).modulate l N aD aE r b
    (∫ p, f.D p * shellK (masses 0) p) + (∫ p, f.T p * shellK (masses 1) p) +
      (∫ p, f.E p * shellK (masses 2) p) ≤ N * z.thermal 0 := by
  let y := calibrated z
  have u := energy_le y.D (by norm_num : (0:ℝ) ≤ 1/2) hN aD r b hl
  have v := energy_le y.T (by norm_num : (0:ℝ) ≤ 1/2) hN 0 r b hl
  have w := energy_le y.E zero_le_one hN aE r b hl
  refine (add_le_add (add_le_add u v) w).trans_eq ?_
  rw [← baseline z]
  dsimp only [y]
  ring

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
