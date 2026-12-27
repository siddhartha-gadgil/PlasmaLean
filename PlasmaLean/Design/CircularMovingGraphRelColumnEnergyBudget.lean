/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyError
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialDrift

/-! # Annular weights and their bounds in the dissipation estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Energy

open Change.Harmonic

/-- The cutoff and profile share a budget for mass and transport. The
pointwise bound B is only needed on errors that vanish at fixed cutoff. -/
structure Budget (h R A K B : ℝ) (χ : Y → ℝ) (u : ℝ → ℝ) : Prop where
  band : Annulus h R χ
  profile : Change.Harmonic.Profile u
  nonneg : ∀ a, 0 ≤ a → 0 ≤ u a
  costs : Radial.Control A K χ u
  bound : 0 ≤ B
  sup : ∀ x, Change.Harmonic.weight χ u x ≤ B

variable {h R A K B : ℝ} {χ : Y → ℝ} {u : ℝ → ℝ}

namespace Budget

theorem exists_bound (c : Annulus h R χ) (d : Change.Harmonic.Profile u)
    (j : ∀ a, 0 ≤ a → 0 ≤ u a) (l : Radial.Control A K χ u) :
    ∃ B, Budget h R A K B χ u := by
  obtain ⟨M,m⟩ := (weight_compact c u).isCompact.exists_bound_of_continuousOn
    (Change.Harmonic.weight_smooth c d.smooth).continuous.continuousOn
  refine ⟨max 0 M,c,d,j,l,le_max_left _ _,fun x => ?_⟩
  by_cases p : x ∈ tsupport (Change.Harmonic.weight χ u)
  · exact le_max_of_le_right ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using m x p))
  rw [image_eq_zero_of_notMem_tsupport p]
  exact le_max_left _ _

variable (c : Budget h R A K B χ u)

include c

theorem radial : SpinFree (Change.Harmonic.weight χ u) := by
  intro z p q l
  simp only [Change.Harmonic.weight,c.band.radial z p q l,l]

theorem range {x : Y} (m : x ∈ tsupport χ) : ‖x.2‖ ∈ Icc h R := by
  have p : IsClosed {z : Y | ‖z.2‖ ∈ Icc h R} :=
    isClosed_Icc.preimage continuous_snd.norm
  refine closure_minimal (t:=_ ) ?_ p m
  intro y l
  exact ⟨le_of_not_gt (fun a => l (c.band.off y a)),le_of_not_gt (fun a => l (c.band.cap y a))⟩

omit c in
theorem supported {x : Y} (l : Change.Harmonic.weight χ u x ≠ 0) : x ∈ tsupport χ := by
  apply subset_tsupport
  exact fun g => l (by simp [Change.Harmonic.weight,g])

theorem rate {b : ℝ} (α : ℝ) (pb : 0 < b) (m : 2*b ≤ h) (x : Y)
    (l : Change.Harmonic.weight χ u x ≠ 0) :
    x ∈ tsupport χ ∧ 0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R ∧ softRate α b x.2 = α/‖x.2‖^3 := by
  have t := supported l
  obtain ⟨a,d⟩ := c.range t
  exact ⟨t,c.band.pos.trans_le a,d,softRate_eq _ pb (by linarith)⟩

end Budget

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
