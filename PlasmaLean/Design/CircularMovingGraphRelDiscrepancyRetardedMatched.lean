/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedObserved
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSolution
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabKinetic

/-! # Axial agreement and endpoint control for the local Maxwell pair -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) {t S T R L C e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots} {g G : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
open Wedge
variable {T₀ : ℝ}
theorem shield_start {X Y : Space → Space}
    (h : ∀ᵐ x ∂volume.restrict A, |c.axial x| < T₀+2 → X x = Y x) :
    Maxwell.trim (shield c T₀) (X - Y) =ᵐ[volume.restrict A] 0 := by
  filter_upwards [h] with x hx
  by_cases z : shield c T₀ x = 0
  · simp [Maxwell.trim,z]
  simp [Maxwell.trim,hx (shield_support c T₀ z)]

theorem shield_final {X Y X' Y' : Space → Space} {f : Cone.Box}
    (h : ∀ᵐ x ∂volume.restrict A, lift c f (WithLp.toLp 2 (t,x)) ≠ 0 →
      |c.axial x| ≤ T₀+1 ∧ lift c f (WithLp.toLp 2 (t,x)) ≤ ‖X x-X' x‖ + ‖Y x-Y' x‖) :
    Maxwell.FinalBound t A c f (Maxwell.trim (shield c T₀) (X-X'))
      (Maxwell.trim (shield c T₀) (Y-Y')) := by
  filter_upwards [h] with x hx
  by_cases z : lift c f (WithLp.toLp 2 (t,x)) = 0
  · rw [z]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  simpa only [Maxwell.trim,shield_inside c T₀ (hx z).1,one_smul,Pi.sub_apply] using (hx z).2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
