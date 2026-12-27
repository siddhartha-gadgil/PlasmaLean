/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierExpand
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimJoint

/-! # A pointwise estimate for the actual six-species test -/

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

def RimCost (i : Fin 6) (α Z₀ P₀ η : ℝ) (v : ℝ → ℝ) (J : ℝ → Y × Y → ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ x : Y × Y,
    |fderiv ℝ (Radial.ringCut Z₀ P₀ (2*η)) x.1 (speciesFlow r i t x.1)| *
    Variation.base v x.1 * rectangle η η (x.2-x.1) *
    phi (depth α η x.1) (increment η (speciesPhase r i t) x) ≤ J t x ∧
    Radial.ringCut Z₀ P₀ (2*η) x.1 * Variation.base v x.1 * rectangle η η (x.2-x.1) ≤ J t x

def observed (η : ℝ) (v : ℝ → ℝ) (U : ℝ → Y → ℝ) (t : ℝ) :=
  Variation.pair η v (U t) (rectangle η η)

def Pointwise (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α Z₀ P₀ η N H₀ : ℝ)
    (v ψ : ℝ → ℝ) (W J : ℝ → Y × Y → ℝ) (t : ℝ) (x : Y × Y) :=
  let U := speciesPhase r i
  work r Q i α η W (timePart W) t x + H₀ * W t x +
    (-deriv ψ t) * (3/4) * observed η v U t x ≤
    (-deriv ψ t) * Rim.missing Z₀ P₀ η v (U t) x +
    ψ t * (N * ordinary (2*P₀+1) η v U t x + 2 * observed η v (slice (Q i)) t x) +
    N * singularPart (2*P₀+1) η v U t x + (2 + 2 * |H₀|) * J t x

theorem point (a : Ready r i η (2*P₀) A C v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z₀) (b : 0 < P₀) (w : Variation.Weight ε v)
    (c : 0 ≤ C) (f : 0 ≤ F) (l : 0 ≤ B) (rim : RimCost r i α Z₀ P₀ η v J)
    {t : ℝ} (ht : t ∈ Icc 0 T) (dψ : deriv ψ t ≤ 0) (x : Y × Y)
    (law : ∀ s, 0 < s → angle i s = α/s^3)
    (h : Line.electric H (normalCurrent r) (t,x.1.1) = signalE r (t,x.1.1) ∧
      Line.magnetic H (normalCurrent r) (t,x.1.1) = signalB r (t,x.1.1))
    (kh : rectangle η η (x.2-x.1) ≤ B * FrontPair.J η (x.2-x.1))
    (fh : ‖x.1.2‖ ≤ 2*P₀ → |flowChange η (speciesFlow r i t) x| ≤
      F * FrontPair.J η (x.2-x.1) * (1 + strip η (t,x.1.1)/η))
    (gh : ∀ q : Space, 0 < ‖q‖ → ‖q‖ ≤ 2*P₀ →
      |applied r i G (t,x.1.1) q| ≤ beta x.1.1 * v ‖q‖ * (C * (1 + strip η (t,x.1.1)/η))) :
    Pointwise r Q i α Z₀ P₀ η (C*B+2*F) H₀ v ψ (probe η Z₀ P₀ ψ G) J t x := by
  have g : G ((t,x.1.1),x.1.2) ≤ 2 * Variation.base v x.1 := by
    rw [Variation.base,← mul_assoc]
    exact a.major _ ht _
  have e := motion r a p z b w c f l ht x α kh fh gh
  obtain ⟨u,v₀⟩ := rim _ ht x
  unfold Pointwise work
  dsimp only
  rw [split r a.toFactor j p z b t x law h]
  exact expansion_bound (j.range t ht) dψ (Radial.unit_bound ..) (a.nonneg _ ht x.1)
    g (a.minor _ ht x.1) (rectangle_nonneg p p _) (w.base_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_le_phi ..) u v₀
    (mul_nonneg (by positivity) (singular_pos w _ p ..)) e

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
