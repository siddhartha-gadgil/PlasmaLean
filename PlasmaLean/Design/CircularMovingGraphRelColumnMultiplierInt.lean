/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierUniform
public import PlasmaLean.Design.CircularMovingGraphRelColumnOrdinarySlot
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionActual

/-! # Time and space integrability before using the envelope -/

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

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

variable {ε B F H₀ : ℝ} {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {J : ℝ → Y × Y → ℝ}

variable {W : ℝ → Y × Y → ℝ} {S : Set Y} {N R I D₀ : ℝ}

theorem work_int (w : Absorption.Test T η (2*P₀) A S W (timePart W))
    (src : SourceRep T L d par (linePhase r.b r.g) Q) (i : Fin 6) (α : ℝ) :
    JointInt T W ∧ JointInt T (work r Q i α η W (timePart W)) := by
  have a : Confined T W := Confined.joint_cont w.continuous
  have c : Continuous (depth α η) := by
    unfold depth
    by_cases h : α = 0
    · simp only [h,ite_true]; exact continuous_const
    simp only [ite_eq_right h]
    exact (radius_smooth η).continuous
  have k : Confined T (work r Q i α η W (timePart W)) :=
    ((w.confined_adjoint α (confined_flow r i)).mul
      (((confined_phase r i).increment_pair η).radial_scale c (depth_pos α η)
        phi_smooth)).add (a.mul (((confined_source r src i).increment_pair η).through continuous_abs))
  refine ⟨a.joint (w.compact.prod w.compact) (fun t ht x hx => (w.off t ht x hx).1),
    k.joint (w.compact.prod w.compact) ?_⟩
  intro t ht x hx
  simp only [work,w.adjoint_off α _ ht _ hx,(w.off t ht x hx).1,zero_mul,zero_add]

theorem observed_int (i : Fin 6) (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (w : Variation.Weight ε v) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) :
    JointInt T (observed η v (speciesPhase r i)) ∧
      JointInt T (observed η v (slice (Q i))) := by
  obtain ⟨_,_,u⟩ := Direct.source_slots src
  exact ⟨Variation.pair_time (species_meas r i) (ae_of_all _ (Variation.species_slot r i))
    w p q l (Variation.kernel_rectangle p),
    Variation.pair_time (slice_meas (src.meas i)) (ae_of_all _ fun t => u t i)
      w p q l (Variation.kernel_rectangle p)⟩

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
