/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateWidth

/-! # Scaling from a shell volume to an area over the square root of exposure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

theorem charge_scale {a L₀ M₀ ℓ t V u v : ℝ}
    (p : 0 < ℓ) (e : 1 ≤ a) (g : a^2 ≤ t)
    (j : 0 ≤ u) (k : 0 ≤ v)
    (h : V ≤ M₀*(3*width L₀ a t ℓ)) (n : 0 ≤ V) :
    ℓ^3 * V * u * 9 + ℓ^3 * V * v * 9 * (2/(a^2/t)) ≤
      108*M₀*L₀*(u+v)/a * ℓ^2 := by
  have r : 0 < a := by linarith
  have q : 0 < t := lt_of_lt_of_le (by positivity) g
  have h₁ : 1 ≤ 2/(a^2/t) := by
    rw [le_div_iff₀ (by positivity),one_mul,div_le_iff₀ q]
    linarith
  refine le_trans (b:=ℓ^3*V*(u+v)*9*(2/(a^2/t))) ?_ ?_
  · rw [mul_add,add_mul,add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h₁) le_rfl
  refine le_trans (b:=ℓ^3*(M₀*(3*width L₀ a t ℓ))*(u+v)*9*(2/(a^2/t))) ?_ ?_
  · gcongr
  unfold width
  exact le_of_eq (by field_simp; ring)

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
