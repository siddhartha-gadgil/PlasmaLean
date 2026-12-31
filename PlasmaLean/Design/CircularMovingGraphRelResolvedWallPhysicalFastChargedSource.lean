/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedMask

/-! # The projected charged system has the same source constants -/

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

def trim (G : ℝ → Cell → Cell) (t : ℝ) (x : Cell) := project (G t x)

theorem trim_lip (a : Source q T ρ M N P G) (t : ℝ) : LipschitzWith a.K (trim G t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  apply le_trans _ ((a.lip t).dist_le_mul x y)
  rw [dist_eq_norm,dist_eq_norm,trim,trim,← map_sub]
  exact project_norm _

theorem project_box {C : ℝ} {x : Cell} (c : 0 ≤ C) (b : Box C x) : Box C (project x) := by
  filter_upwards [b,project_eq x] with y i j
  rw [j]
  split
  · exact ⟨le_rfl,c⟩
  · exact i

theorem project_charge (n : q 5 = 0) (x : Cell) :
    (∫ y, project x y * q y.1 ∂Species.μ) = ∫ y, x y * q y.1 ∂Species.μ := by
  apply integral_congr_ae
  filter_upwards [project_eq x] with y i
  rw [i]
  split
  · rename_i h
    rw [h,n,mul_zero,mul_zero]
  · rfl

theorem live_fuel {i : Fin 6} (j : i ∈ fuels) : i ≠ 5 := by
  rcases j with e|e <;> rw [e] <;> norm_num

/-- Removing uncharged births leaves the charge conservation, positivity,
support and fuel bounds of the gain intact. -/
def projected (a : Source q T ρ M N P G) (n : q 5 = 0) : Source q T ρ M N P (trim G) where
  K := a.K
  joint := project.continuous.comp a.joint
  lip := trim_lip a
  zero := by intro t; rw [trim,a.zero,map_zero]
  safe :=
    { start := a.safe.start
      growth := a.safe.growth
      loss := a.safe.loss
      joint := (project.continuous.comp a.joint).continuousOn
      lip := fun t _ => (trim_lip a t).lipschitzOnWith
      gain := fun t h x b =>
        project_box (add_nonneg (mul_nonneg a.safe.loss (a.safe.pos t h.1).le)
          a.safe.growth) (a.safe.gain _ h x b) }
  consumes := by
    intro t h x b j
    filter_upwards [a.consumes t h x b j,project_eq (G t x)] with y i p l
    rw [trim,p,ite_eq_right (live_fuel l)]
    exact i l
  charged := by
    intro t h x b
    exact (project_charge n _).trans (a.charged t h x b)
  reach := by
    intro t h r g x j
    filter_upwards [a.reach t h r g x j,project_eq (G t x)] with y i p l
    rw [trim,p,i l,ite_self]

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
