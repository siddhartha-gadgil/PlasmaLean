/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedError

/-! # Replacement on the empty channel allows arbitrary neutron strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Charged
open MaxwellGroup Discrepancy.Comparison Discrepancy.Exterior
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {r r' : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (r i)} {h' : ∀ i, Measurable (r' i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η s : ℝ}

def replace (α : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => if i = 5 then α 0 else α i

theorem large {p : (Fin 6 → ℝ) → Prop} (h : ∀ᶠ α in atTop, p α) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, i ≠ 5 → H ≤ α i) → p (replace α) := by
  obtain ⟨b,k⟩ := eventually_atTop.1 h
  refine ⟨‖b‖+1,by positivity,fun α h => k _ (fun i => ?_)⟩
  have l := (le_abs_self (b i)).trans ((norm_le_pi_norm b i).trans (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 by norm_num)))
  rw [replace]
  split
  · exact l.trans (h 0 (by norm_num))
  · rename_i v
    exact l.trans (h i v)

def law (α : Fin 6 → ℝ) := fun i r => α i/(r:ℝ)^3

theorem measurable (α : Fin 6 → ℝ) (i : Fin 6) : Measurable (law α i) := by
  unfold law
  fun_prop

theorem rates (α : Fin 6 → ℝ) (i : Fin 6) (j : i ≠ 5) :
    law α i = law (replace α) i := by
  funext t
  rw [law,law,replace,ite_eq_right j]

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
