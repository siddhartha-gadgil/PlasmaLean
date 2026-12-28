/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetTrace

/-! # Both thermal fluxes vanish away from the two pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Net

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- At any given time, all four thermal number and laboratory energy
fluxes vanish in both homogeneous cells and in the undisturbed vacuum. -/
theorem off {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      ∀ i, r.system.flux i t z = 0 ∧ r.system.energyFlux i t z = 0 := by
  filter_upwards [r.valid.locality.clear t ht] with z h hz i
  obtain ⟨e,f⟩ := collar_iff.mp hz
  specialize h e f
  by_cases k : Dilation.back (SI.light*Λ) z ∈ core v.R v.z
  · exact ⟨(h.first k).fixed.quiet i,(h.first k).fixed.energy_flux i⟩
  by_cases w : Dilation.back (SI.light*Λ) z ∈ core v.S v.w
  · exact ⟨(h.second w k).fixed.quiet i,(h.second w k).fixed.energy_flux i⟩
  have m : r.system.Vacant t z := (h.outside w).empty
  refine ⟨m.quiet i,?_⟩
  rw [SI.System.phase_energyFlux,m i,integral_zero_measure]

theorem off_energy {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      r.input.state.signals.flux t z = 0 := by
  filter_upwards [off r ht] with z h hz
  change r.system.rate t z = 0
  simp only [SI.System.rate,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => (h hz i).2

theorem off_species (i : PulseSpecies) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      r.input.state.signals.current i t z = 0 :=
  (off r ht).mono fun _ h m => (h m (position i)).1

variable {B bad D : Set Space} {M Z Y : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {p : PulseRate 10}

/-- The same absolute bound works on every cut, independently of its
geometry. The constant Y bounds the density and its local source. -/
theorem transport (pl : 0 < Λ) (mw : MeasurableSet W)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad)
    (h : Balance W 10 Z ρ S J)
    (density : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖ρ t x‖ ≤ Y)
    (source : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖S t x‖ ≤ Y)
    (py : 0 ≤ Y) (zero : ∀ t ∈ I, ∀ᵐ x ∂volume,
      x ∉ collar v (SI.light*Λ) (SI.light*13) → J t x = 0)
    (dw : D ⊆ W) (tr : Trace D J p) (u : ℝ) (hu : u ∈ I) (t : ℝ) (ht : t ∈ I) :
    |∫ a in u..t, p.rate a| ≤ 12 * (M * (SI.light*Λ)^2 * Y) := by
  let V := frontier (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z) ∪
    frontier (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w)
  let U := thickening (SI.light*23) V
  have s : U ⊆ bad :=
    (thickening_subset_cthickening _ _).trans (collar_subset w le_rfl)
  have c : collar v (SI.light*Λ) (SI.light*13) ⊆ U :=
    cthickening_subset_thickening' (mul_pos light_pos (by norm_num))
      (mul_lt_mul_of_pos_left (by norm_num) light_pos) V
  apply (interval mw h density source py (collar_compact _ (mul_pos light_pos pl) _)
    isOpen_thickening c (measure_ne_top_of_subset s w.finite) zero dw tr hu ht).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((measureReal_mono s w.finite).trans w.size) py) (by norm_num)

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
