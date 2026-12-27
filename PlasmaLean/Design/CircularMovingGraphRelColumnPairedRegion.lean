/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedBound
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPrincipalActual

/-! # The paired inequality on the recovered density and source -/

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

namespace Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {W W' : ℝ → Y × Y → ℝ} {η P₀ L₀ α a b : ℝ} {S : Set Y}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

open Translate

variable {rate : Fin 6 → ℝ} {χ : Y → ℝ} {b₀ : ScalePath} {v : ℝ → ℝ}
    {C D₀ : ℝ}

def rawIntegral (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α η : ℝ)
    (W W' : ℝ → Y × Y → ℝ) :=
  total T (fun t => principal α η (W t) (W' t) (speciesFlow r i t)
    (speciesPhase r i t) (slice (Q i) t))

def initialIntegral (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (η : ℝ)
    (W : ℝ → Y × Y → ℝ) :=
  ∫ x, W 0 x * phi (radius η x.1) (increment η (seedProfile l r₀ Z i) x)

theorem Test.normal (test : Test T η P₀ L₀ S W W') :
    ∃ Z₀ : ℝ, ∀ t ∈ Icc 0 T, ∀ x, W t x ≠ 0 → |x.1.1| ≤ Z₀ := by
  obtain ⟨Z₀,h⟩ := test.compact.exists_bound_of_continuousOn
    (continuous_fst (X:=ℝ) (Y:=Space)).continuousOn
  refine ⟨Z₀,fun t ht x l => ?_⟩
  have g := (test.support ht (subset_tsupport _ l)).1
  rw [← Real.norm_eq_abs]
  exact h _ g

def Dominated (T η : ℝ) (v : ℝ → ℝ) (W : ℝ → Y × Y → ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ x : Y × Y, W t x ≤
    2 * beta x.1.1 * v ‖x.1.2‖ * rectangle η η (x.2 - x.1)

theorem Test.enlarge (test : Test T η P₀ L₀ S W W') {Z₀ : ℝ}
    (s : η ≤ 1) (z : ∀ t ∈ Icc 0 T, ∀ x, W t x ≠ 0 → |x.1.1| ≤ Z₀)
    (g : ∀ y : Y, |y.1| ≤ Z₀+1 → η ≤ ‖y.2‖ → ‖y.2‖ ≤ P₀+1 → χ y = 1)
    (u : Dominated T η v W) :
    (∀ t ∈ Icc 0 T, Energy.SecondWeight η χ v (W t)) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ tsupport χ ×ˢ tsupport χ, W t x = 0 := by
  have e := fun t ht => Energy.second_of_center (test.band t ht).width s g
    (test.band t ht).nonneg (u t ht) (fun x hx =>
      ⟨z t ht x hx,(test.band t ht).low x hx,(test.band t ht).high x hx⟩)
  exact ⟨fun t ht => (e t ht).1,fun t ht x l =>
    by_contra fun h => l ((e t ht).2 (subset_tsupport _ h))⟩

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
