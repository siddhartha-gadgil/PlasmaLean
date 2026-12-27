/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierPoint

/-! # Uniform transport and field constants on the common time slab -/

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

theorem first_normal {P : ℝ → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ x : Y × Y, P x.1.1 := by
  have a : ∀ᵐ y : Y, P y.1 := Measure.quasiMeasurePreserving_fst.ae h
  exact Measure.quasiMeasurePreserving_fst.ae a

theorem uniform_point (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (b : 0 < P₀) (c : 0 ≤ C) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {η ε v Z₀ A G ψ J}, 0 < η → η ≤ 1 →
      Variation.Weight ε v → 0 < Z₀ → Ready r i η (2*P₀) A C v G → Terminal T ψ →
      (∀ t ∈ Icc 0 T, deriv ψ t ≤ 0) → RimCost r i α Z₀ P₀ η v J →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x,
        Pointwise r Q i α Z₀ P₀ η N H₀ v ψ (probe η Z₀ P₀ ψ G) J t x := by
  obtain ⟨F,f,k⟩ := ball_flow r i (2*P₀)
  obtain ⟨B,l,u⟩ := ball_control
  refine ⟨C*B+2*F,by positivity,?_⟩
  intro η ε v Z₀ A G ψ J p q w z a j y m
  filter_upwards [ae_restrict_mem measurableSet_Ioc,Measure.ae_ae_of_ae_prod (signal_eq r),
    Measure.ae_ae_of_ae_prod a.estimate] with t ht e g
  have ht' := Ioc_subset_Icc_self ht
  filter_upwards [first_normal e,first_normal g] with x h d
  exact point r a j p z b w c f l m ht' (y t ht') x law h (u _ p _)
    (k t ht' η p q x) d

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
