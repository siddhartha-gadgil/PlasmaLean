/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupUnits

/-! # The six-species launch meets the measured preparation budget in joules -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)
open Mild.Pulse
open Stability Cuts
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {θ : Mollifier.Traces v} {J : Gaps θ}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10}
    {d : BalancedPulse b W S w Λ L F hi rate} {u : ℝ → Space → Cell}

/-- All costs refer to the same six distributions at time zero.
The surplus between the prescribed absorbed energy and the launch
kinetic energy is assigned to preparation. This is an energy ledger,
without a dynamical law for producing these initial data. -/
structure Paid (u : ℝ → Space → Cell) : Prop where
  numbers : ∀ i, Integrable (fun z => 10^20 * rawCount (Operation.restore u 0 z) i)
  initial : Integrable (fun z => Spatial.pressureUnit * totalHeat (Operation.restore u 0 z))
  losses : Integrable (localLoss u)
  nonnegative : 0 ≤ᵐ[volume] localLoss u
  electrons : 0 < particles u 2
  fuel : particles u 0 + particles u 1 = particles u 2
  absent : ∀ i : Fin 6, 3 ≤ i → particles u i = 0
  hot : 0 < kinetic u
  ceiling : kinetic u ≤ 48.84 * Fusion.keV * particles u 2
  margin : 1.16 * Fusion.keV * particles u 2 ≤ ∫ z, localLoss u z
  total : kinetic u + (∫ z, localLoss u z) = 50 * Fusion.keV * particles u 2

theorem paid (tr : d.evolution.Traced u) : Paid u := by
  have a := budget tr
  have p := d.length
  obtain ⟨n,h,l⟩ := a.measured
  have j := a.preparation
  unfold startup at j
  have m : 1.16 * Fusion.keV * particles u 2 ≤ ∫ z, localLoss u z := by
    rw [particles,← integral_const_mul]
    exact integral_mono_ae ((n 2).const_mul _) l (local_margin tr)
  refine ⟨n,h,l,local_nonneg tr,?_,?_,?_,?_,?_,m,j⟩
  · rw [particles_eq p]
    exact mul_pos (mul_pos (by norm_num) (pow_pos (mul_pos Spatial.light_pos p) 3)) a.count_pos
  · rw [particles_eq p,particles_eq p,particles_eq p,← mul_add,a.fuel]
    rfl
  · intro i hi
    rw [particles_eq p,a.absent i hi,mul_zero]
  · rw [kinetic_eq p,a.identity]
    exact mul_pos (mul_pos Distributed.jouleUnit_pos (pow_pos p 3)) a.heat_pos
  · linarith only [j,m]

theorem Paid.positive (k : Paid u) :
    0 < ∫ z, localLoss u z :=
  (mul_pos (by norm_num [Fusion.keV]) k.electrons).trans_le k.margin

theorem Budget.loss_eq (a : Budget u Λ) (p : 0 < Λ) :
    (∫ z, localLoss u z) = Distributed.jouleUnit * Λ^3 * preparationLoss u Λ := by
  have j := a.preparation
  rw [startup_eq p,kinetic_eq p,← a.absorbed,mul_add] at j
  exact add_left_cancel j

/-- The dimensionless performance calculation charges the full loss
measured in joules, with the 17589 keV event calibration. -/
theorem Budget.calibrated (a : Budget u Λ) (p : 0 < Λ) (Y : ℝ) :
    17589 * Fusion.keV * (10^20 * (SI.light*Λ)^3 * Y) /
      (kinetic u + ∫ z, localLoss u z) =
    17589 * Y / (50 * electrons u Λ) := by
  rw [a.preparation,startup_eq p]
  have e : 17589 * Fusion.keV * (10^20 * (SI.light*Λ)^3 * Y) =
      Distributed.jouleUnit * Λ^3 * (17589 * Y) := by
    rw [Distributed.jouleUnit,Spatial.pressureUnit]
    ring
  rw [e,mul_div_mul_left _ _ (mul_pos Distributed.jouleUnit_pos (pow_pos p 3)).ne']

theorem funded (d : BalancedPulse b W S w Λ L F hi rate)
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) (r : rate = fun i t => α i / t^3) :
    ∃ u, d.evolution.Traced u ∧ Budget u Λ ∧ Paid u := by
  obtain ⟨u,h⟩ := d.evolution.every b.box (SheetRun.cube_rates ha r L).2.2
  exact ⟨u,h,budget h,paid h⟩

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
