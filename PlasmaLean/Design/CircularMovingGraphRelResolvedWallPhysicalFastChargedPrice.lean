/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedRate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFrequency

/-! # Transport estimate after erasing freely streaming neutrons -/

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

theorem cut_drag (χ : Weight) (m q : Fin 6 → ℝ) (D H : Flight.Field) (t : ℝ) :
    drag (cut χ) m q D H t = (Mild.marked slots).indicator (drag χ m q D H t) := by
  ext z
  by_cases p : z.2.1 = 5 <;> simp [drag,timeSlope,eval,stream,cut,Mild.marked,slots,p]

theorem price {e C A : ℝ} (v : Diffusive.DragPrice χ e C T A P) :
    Diffusive.DragPrice (cut χ) e C T A P := by
  intro D H t u e h
  rw [cut_drag]
  have w := v D H t u e h
  exact ⟨bound w.1,fun z g => w.2 z (fun f => g (by
    by_cases m : z ∈ Mild.marked slots <;> simp [m,f]))⟩

theorem after_layer {r : Preparation} {c e : ℝ} {x : Zone r c 1} {W : Data}
    (u : Bound (eval χ s - radialSeed x e W) η) :
    Bound (eval (cut χ) s - radialSeed x e W) η := by
  have v := bound u
  rw [cut_sub,seed_eq] at v
  rw [cut_eval]
  exact v

theorem substituted {α : Fin 6 → ℝ} (g : ∀ i, i ≠ 5 → η ≤ α i) :
    ∀ i, η ≤ replace α i := by
  intro i
  rw [replace]
  split
  · exact g 0 (by norm_num)
  · exact g i ‹_›

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
