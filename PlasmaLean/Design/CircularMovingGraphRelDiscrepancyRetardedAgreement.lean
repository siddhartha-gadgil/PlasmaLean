/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedShield
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient

/-! # Eliminating the charge and profile errors on the axial transition -/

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
variable {T₀ C₀ : ℝ} {m : Fin 6 → Remove.Domain → ℝ}

theorem phase_agreement (p : Packet.Discrepancy T₀ L C₀ m)
    (l : t ≤ T₀) (lr : L ≤ R) (h : IsCompact A)
    (diff : ∀ i, ∀ᵐ y ∂phaseMeasure t L A, shield c T₀ y.1.snd ≠ 0 →
      |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ pulled c m i y) (i : Fin 6) :
    ∀ᵐ y ∂phaseMeasure t R A, (slots (cropped L g) - slots (c.phase r)) i y ≠ 0 →
      fderiv ℝ (shield c T₀) y.1.snd = 0 := by
  filter_upwards [diff_mask c r p lr l h (shield_bound c T₀) i (diff i),
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (section_meas t h.measurableSet))]
    with y e hy nz
  by_contra b
  obtain ⟨j,k⟩ := shield_deriv c T₀ b
  have n := mul_ne_zero j nz
  have z : pulled c m i y ≠ 0 := ((abs_pos.mpr n).trans_le e).ne'
  have u := (p.support i (Rotate.change c y) ⟨hy.1.1,hy.1.2.le.trans l⟩ z).1
  change |c.axial y.1.snd| < y.1.fst at u
  linarith [hy.1.2]

theorem gap_agreement
    {U : Spacetime → Transport.Values}
    (off : ∀ᵐ x ∂region t A, T₀+1 < |c.axial x.snd| → |c.axial x.snd| < T₀+2 →
      fieldGap c r U x = 0) :
    (∀ᵐ x ∂region t A, Maxwell.Outside (shield c T₀)
      ((Transport.electric ∘ U) - raisedField c (signalE r)) x) ∧
    (∀ᵐ x ∂region t A, Maxwell.Outside (shield c T₀)
      ((Transport.magnetic ∘ U) - raisedField c (signalB r)) x) := by
  have aux : ∀ᵐ x ∂region t A, fderiv ℝ (shield c T₀) x.snd ≠ 0 →
      Transport.electric (U x) - raisedField c (signalE r) x = 0 ∧
      Transport.magnetic (U x) - raisedField c (signalB r) x = 0 := by
    filter_upwards [off] with x hx a
    obtain ⟨u,v⟩ := shield_deriv c T₀ a
    have j := hx v (shield_support c T₀ u)
    unfold fieldGap at j
    have q := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp j
    exact ⟨norm_eq_zero.mp q.1,norm_eq_zero.mp q.2⟩
  exact ⟨aux.mono fun _ h b => (h b).1,aux.mono fun _ h b => (h b).2⟩
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
