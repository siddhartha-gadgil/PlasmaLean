/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelPanel

/-! # The accepted physical channel on bounded incident momenta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open scoped ContDiff

/-- The 0.1 keV transition widths give support inside the accepted range and
a plateau on the full interval from 9 to 81 keV. -/
def gate (E : ℝ) := smoothTransition (10*(E-8.9))*smoothTransition (10*(81.1-E))

/-- The new relative gate is smooth. -/
theorem gate_smooth : ContDiff ℝ ∞ gate := by
  unfold gate
  exact (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- Relative acceptance never amplifies the rate. -/
theorem gate_range (x : ℝ) : gate x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

/-- Full acceptance on the lower-sample energy band. -/
theorem gate_full {x} (hx : x ∈ Icc (9:ℝ) 81) : gate x = 1 := by
  rw [gate,smoothTransition.one_of_one_le (by linarith only [hx.1] : 1 ≤ 10*(x-8.9)),
    smoothTransition.one_of_one_le (by linarith only [hx.2] : 1 ≤ 10*(81.1-x)),one_mul]

/-- Vanishing off the prescribed band, including at its endpoints. -/
theorem gate_off {x} (hx : x ∉ Ioo (8.9:ℝ) 81.1) : gate x = 0 := by
  unfold gate
  by_cases h : 8.9 < x
  · have r : 81.1 ≤ x := le_of_not_gt fun t => hx ⟨h,t⟩
    rw [smoothTransition.zero_of_nonpos (by linarith only [r] : 10*(81.1-x) ≤ 0),mul_zero]
  · rw [smoothTransition.zero_of_nonpos (by linarith only [h] : 10*(x-8.9) ≤ 0),zero_mul]

/-- The accepted physical rate before the two individual incident factors.
The cross section is sampled at true center-frame energy. -/
def channel (c : ℝ) (i : Collision.Incident) : ℝ := gate i.E * (sigma c i.E * i.flux)

/-- The two reduced mass conventions agree after applying the SI speed conversion. -/
theorem reduced_conversion :
    320435326800000*(Collision.reduced/2)/Bosch.reduced Bosch.D Bosch.Tm =
      (299792458:ℝ)^2 := by
  norm_num [Collision.reduced,Collision.M,Collision.D,Collision.T,restEnergy,Bosch.reduced,
    Bosch.D,Bosch.Tm]

/-- The classical comparison multiplier in the lab flux theorem uses precisely
the speed argument in the Bosch panel proof. -/
theorem speed_eq (i : Collision.Incident) :
    i.speed = Bosch.speed (Bosch.reduced Bosch.D Bosch.Tm) i.E₀ := by
  symm
  rw [Bosch.speed,Collision.Incident.E₀]
  have q : 320435326800000*(Collision.reduced*‖i.u-i.v‖^2/2) /
      Bosch.reduced Bosch.D Bosch.Tm = (299792458*‖i.u-i.v‖)^2 := by
    rw [mul_pow,← reduced_conversion]
    ring
  rw [q,Real.sqrt_sq (by positivity)]
  rfl

/-- Nonnegative lab flux, including at zero relative momentum. -/
theorem flux_nonneg (i : Collision.Incident) : 0 ≤ i.flux :=
  le_trans (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (norm_nonneg _))) i.flux_bounds.1

/-- A nonzero physical channel always meets the kinematic acceptance hypotheses. -/
theorem active {c : ℝ} {i : Collision.Incident} (p : channel c i ≠ 0) : i.Accepted := by
  by_contra e
  exact p (by rw [channel,gate_off (fun u => e (Ioo_subset_Icc_self u)),zero_mul])

/-- The actual and classical arguments lie on the same widened panel. -/
theorem true_panel {j} {i : Collision.Incident} (p : i.E₀ ∈ panel j) :
    i.E ∈ Icc (left j) (right j) :=
  ⟨(mul_le_mul_of_nonneg_left p.1 (by norm_num : (0:ℝ) ≤ 0.9997)).trans i.energy_ratio.1,
    i.energy_ratio.2.trans p.2.le⟩

/-- Bounds on the relative channel, with the speed evaluated at the Gaussian energy
and the cross section at the exact relativistic energy. -/
theorem channel_panel {c} (hc : c ∈ Icc (52000:ℝ) 52002)
    {i : Collision.Incident} {j} (hj : j ∈ grid) (p : i.E₀ ∈ panel j) :
    channel c i ∈ Icc (lower j) (upper j) := by
  obtain ⟨_,_,l,_,_,d⟩ := node_bounds hj
  have v := true_panel p
  have b := sample_bounds l d hc
    Bosch.nominal_reduced v (widen hj p)
  rw [← speed_eq] at b
  have z := sigma_nonneg (by linarith only [hc.1] : 0 ≤ c) (l.trans_le v.1)
  have n := mul_nonneg z (flux_nonneg i)
  have ge := gate_range i.E
  constructor
  · unfold lower
    split
    · rename_i h
      rw [channel,gate_full (show i.E ∈ Icc 9 81 from ⟨h.1.trans v.1,v.2.trans h.2⟩),one_mul]
      linarith only [b.1,mul_le_mul_of_nonneg_left i.flux_bounds.1 z]
    · exact mul_nonneg ge.1 n
  · unfold upper
    split
    · refine (mul_le_of_le_one_left n ge.2).trans ?_
      linarith only [b.2,mul_le_mul_of_nonneg_left i.flux_bounds.2 z]
    · rename_i h
      have e : i.E ∉ Ioo 8.9 81.1 := fun x => h ⟨x.1.le.trans v.2,v.1.trans x.2.le⟩
      rw [channel,gate_off e,zero_mul]

/-- Global pointwise sandwich by the two energies-only step functions. -/
theorem channel_bounds {c} (hc : c ∈ Icc (52000:ℝ) 52002) (i : Collision.Incident) :
    channel c i ∈ Icc (step lower i.E₀) (step upper i.E₀) := by
  by_cases h : i.E₀ ∈ Ico (8:ℝ) 82
  · obtain ⟨j,hj,p⟩ := panel_cover h
    rw [step_eq _ hj p,step_eq _ hj p]
    exact channel_panel hc hj p
  · have z : channel c i = 0 := by
      by_contra e
      exact h (Ioo_subset_Ico_self (i.comparison (active e)).1)
    rw [step_off _ h,step_off _ h,z]
    exact ⟨le_rfl,le_rfl⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
