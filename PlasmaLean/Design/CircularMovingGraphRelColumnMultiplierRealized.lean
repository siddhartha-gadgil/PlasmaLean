/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierSlot
public import PlasmaLean.Design.CircularMovingGraphRelColumnCombineTranslations
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainActual

/-! # A scale-uniform variation bound for the actual six-species solution -/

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

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem physical_source (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    SourceEstimate r Q := by
  obtain ⟨K,k,u⟩ := Gain.realized r src
  refine ⟨K,k,?_⟩
  filter_upwards [u] with t ht η ε h q l v m
  exact ht m h q l

def RegularSeed (s : Seed (charges e)) :=
  ∀ i, ContDiff ℝ 1 (fun p => s.val (i,p))

/-- All choices of the six weights share the constants. In particular a slot
with zero cross section uses the flat weight. -/
theorem realized (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (cl : RegularSeed l) (cr : RegularSeed r₀)
    (front : ∀ i R, FrontPair.Uniform T
      (fun η ρ => FrontPair.joint R η ρ (speciesPhase r i))) :
    ∃ B : ℝ, 0 ≤ B ∧ UniformBound r rate B ∧ Translations r rate (Variation.chainCost B) := by
  obtain ⟨Q,src⟩ := source_rep r.solution.bounds d
  have s (i : Fin 6) := slot r src rate p law i (cl i) (cr i) (front i)
  obtain ⟨B,b,k⟩ := uniform_variation r s (physical_source r src)
  exact ⟨B,b,k,translations_of_bound r k⟩

theorem regular_plasma {a : Preparation} {c N : ℝ} (x : Zone a c N) (e : ℝ) :
    RegularSeed (plasmaSeed x e) := by
  let p := inventory x
  have c : Continuous (Pulse.Exterior.value p.profile 0) :=
    p.joint.comp (continuous_const.prodMk continuous_id)
  have j := p.cell_ae 0
  rw [p.origin e] at j
  have u := Measure.eq_of_ae_eq ((seedCell_ae _).symm.trans j) (plasmaSeed x e).cont c
  intro i
  rw [u]
  exact (p.smooth i).comp (contDiff_const.prodMk contDiff_id)

theorem regular_empty (e : ℝ) : RegularSeed (vacuumSeed (charges e)) :=
  fun _ => contDiff_const

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
