/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundKernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff

variable {J : Space → Space} {C K : Set Space} {ρ κ : ℝ} {N : ℕ} {m : Fin N → Mount}
  {amps : Fin N → ℝ} {P : Space → ℝ} {B : Space → Space}

theorem winding_mem (b : BoundedWinding κ J) (cp : IsCompact C) (off : ∀ x ∉ C, J x = 0) :
    MemLp (volumeField κ J) 2 volume := by
  obtain ⟨R,r⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  obtain ⟨A,_,a⟩ := b.bounded
  have supp (x : Space) (hx : J x ≠ 0) : ‖x‖ ≤ max 1 R :=
    (r x (by_contra fun d => hx (off x d))).trans (le_max_right _ _)
  exact (raw_mem (le_max_left _ _) supp (fun y => (a y).1) b.integrable).const_smul
    (κ/(4*Real.pi))

theorem finite_mem (ok : ∀ i, LoopOK K (m i).line)
    (clear : ∀ i, (m i).Clear K ρ) (κ : ℝ) (amps : Fin N → ℝ) :
    MemLp (volumeField κ (totalCurrent m ρ amps)) 2 volume := by
  obtain ⟨cp,_,off,_⟩ := finite_vacuum (μ := κ) ok clear amps
  exact winding_mem (bounded_winding m clear κ amps) cp off

theorem spatial_mem (s : SpatialFamily m ρ κ amps K P B) {L : ℝ} (pl : 0 < L) :
    MemLp (fun x => volumeField κ (totalCurrent m ρ amps) (L⁻¹ • x)) 2 volume := by
  obtain ⟨_,_,_,_,_,_,_,b,_,_,cp,_,off,_,eq,_⟩ := s L pl
  rw [← funext eq]
  exact winding_mem b cp off

theorem spatial_background (s : SpatialFamily m ρ κ amps K P B) {L : ℝ} (pl : 0 < L) (k : Kernel) :
    let H := fun x => volumeField κ (totalCurrent m ρ amps) (L⁻¹ • x)
    ∃ (u : State) (D : Bath.Burn.Rel.Flight.Field),
      RealState u ∧ (∀ᵐ x, u x = magnetic (H x)) ∧
      (∀ x, readE (k.observe u x) = 0) ∧
      (∀ t, ContDiff ℝ ∞ (D.val t)) ∧
      (∀ t x, D.val t x = readB (k.observe u x)) ∧
      (∀ t x, D.val t x = ∫ y, k.f (x-y) • H y) :=
  let h := spatial_mem s pl
  ⟨coilState h,incident h k,coil_real h,coil_ae h,no_electric h k,incident_smooth h k,
    incident_eq h k,incident_convolution h k⟩

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
