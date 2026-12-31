/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedLocal

/-! # The charged projection preserves cell Lipschitz estimates -/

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

theorem lift (g : Lift L G) : Lift L (trim G) := by
  obtain ⟨k,p,f⟩ := g
  refine ⟨k,p,?_⟩
  intro t x y X Y j l u v
  obtain ⟨A,B,m,n,r⟩ := f t j l u v
  let S := (Lp.memLp A).indicator meas.nullMeasurableSet
  let T := (Lp.memLp B).indicator meas.nullMeasurableSet
  refine ⟨S.toLp _,T.toLp _,?_,?_,le_trans ?_ r⟩
  · filter_upwards [m,project_ae (G t x),S.coeFn_toLp] with z i e k
    rw [trim,e,k]
    by_cases p : z ∈ keep
    · rw [indicator_of_mem p,indicator_of_mem p,i]
    rw [indicator_of_notMem p,indicator_of_notMem p]
  · filter_upwards [n,project_ae (G t y),T.coeFn_toLp] with z i e k
    rw [trim,e,k]
    by_cases p : z ∈ keep
    · rw [indicator_of_mem p,indicator_of_mem p,i]
    rw [indicator_of_notMem p,indicator_of_notMem p]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [S.coeFn_toLp,T.coeFn_toLp,Lp.coeFn_sub A B,Lp.coeFn_sub (S.toLp _) (T.toLp _)]
    with z i q h l
  rw [l,Pi.sub_apply,i,q,h,Pi.sub_apply]
  by_cases p : z ∈ keep <;> simp [p]

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
