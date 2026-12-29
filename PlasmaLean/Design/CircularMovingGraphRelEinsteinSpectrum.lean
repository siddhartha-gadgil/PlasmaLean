/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinReading

/-! # Normalized power spectra on a finite band -/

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

/-- The single-particle spectra may depend on energy and have lines.
The band is supplied explicitly and limits the required brightness. -/
structure Band (L H : ℝ) (S : ℝ → Measure ℝ) : Prop where
  probability : ∀ k ∈ Ioo (0:ℝ) 55, IsProbabilityMeasure (S k)
  support : ∀ k ∈ Ioo (0:ℝ) 55, ∀ᵐ ν ∂S k, ν ∈ Ioc L H

def spectrum (B : Space) (S : ℝ → Measure ℝ) (k : ℝ) :=
  ENNReal.ofReal (powerFactor B * (k*(2*mass+k))) • S k

def incident (L H T : ℝ) := (Ioc L H).indicator (fun _ => T)

variable {L H : ℝ} {S : ℝ → Measure ℝ}

theorem Band.flat (s : Band L H S) (n : 0 ≤ L) (B : Space) (T : ℝ) :
    Flat B (spectrum B S) (incident L H T) T := by
  have support (k : ℝ) (h : k ∈ Ioo 0 55) : ∀ᵐ ν ∂spectrum B S k, ν ∈ Ioc L H := by
    rw [ae_iff,spectrum,smul_apply,ae_iff.mp (s.support k h),smul_zero]
  constructor
  · intro k h
    have := s.probability k h
    constructor
    rw [spectrum,smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  · intro k h
    exact (support k h).mono fun _ m => lt_of_le_of_lt n m.1
  · intro k h
    have := s.probability k h
    rw [Measure.real,spectrum,smul_apply,measure_univ,smul_eq_mul,mul_one,
      ENNReal.toReal_ofReal]
    have j : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
    have r := mass_pos
    have p := h.1
    unfold powerFactor
    positivity
  intro k h
  exact (support k h).mono fun _ m => indicator_of_mem m _

/-- Nonemptiness, independent of any assumed line profile. -/
theorem Band.lines {ν : ℝ → ℝ} (p : ∀ k ∈ Ioo (0:ℝ) 55, ν k ∈ Ioc L H) :
    Band L H (fun k => Measure.dirac (ν k)) := by
  refine ⟨fun _ _ => inferInstance,?_⟩
  intro k hk
  rw [ae_dirac_eq]
  exact p k hk

theorem Band.exists (h : L < H) : ∃ S : ℝ → Measure ℝ, Band L H S :=
  ⟨_,Band.lines (ν := fun _ => H) (fun _ _ => ⟨h,le_rfl⟩)⟩

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
