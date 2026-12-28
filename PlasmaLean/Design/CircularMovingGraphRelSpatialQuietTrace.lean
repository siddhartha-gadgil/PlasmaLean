/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuietFlux

/-! # The physical signed flux on a cut inside the undisturbed plasma -/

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
namespace Cuts

/-- Both endpoints can be chosen after the trace has been selected.
No continuity or choice of a normal representative on the surface is needed. -/
theorem Trace.no_outflow {D : Set Space} {J : ℝ → Space → Space}
    {p : PulseRate 10} (tr : Trace D J p) (d : Regular D)
    (off : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, J t x = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (∫ u in s..t, p.rate u) = 0 := by
  by_contra n
  obtain ⟨g,c,_,a,_,_,_,eq⟩ := tr _ (abs_pos.mpr n)
  have zero (u : ℝ) (hu : u ∈ I) : testFlux g J u = 0 := by
    have f : ∀ᵐ z ∂volume.restrict D, ‖J u z‖ ≤ 0 :=
      (off u hu).mono fun z h => by simp [h]
    simpa using flux_bound d f c a
  have e := eq _ hs _ ht
  have j := intervalIntegral.integral_congr (a := s) (b := t) (μ := volume)
    (f := testFlux g J) (g := fun _ => 0) (fun u hu => zero u (uIcc_subset_Icc hs ht hu))
  rw [j] at e
  simp at e

end Cuts

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open MeteredRun Vacuum

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- All four thermal species, at every time, in the whole protected region. -/
theorem MeteredRun.quiet_flux {D : Set Space} (reg : Regular D)
    (sub : D ⊆ quietCore v (SI.light*Λ)) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume.restrict D, ∀ i, r.system.flux i t z = 0 ∧ r.system.energyFlux i t z = 0 := by
  filter_upwards [ae_restrict_mem reg.op.measurableSet,
    ae_restrict_of_ae (r.valid.locality.clear t ht)] with z hz h i
  have u := sub hz
  have e : z ∉ collar v (SI.light*Λ) (SI.light*13) :=
    fun bad => u.2 (cthickening_mono
      (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)
  obtain ⟨f,g⟩ := collar_iff.mp e
  have d := ((h f g).first u.1).fixed
  exact ⟨d.quiet i,d.energy_flux i⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
