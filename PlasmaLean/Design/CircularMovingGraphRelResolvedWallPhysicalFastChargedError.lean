/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedTrial

/-! # The projected trial has the same numerical error bound -/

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

theorem erased (u : Total) {Z : Species.Phase → ℝ} (q : ⇑u =ᵐ[ν] Z) :
    ⇑(erase u) =ᵐ[ν] (Mild.marked slots).indicator Z := by
  filter_upwards [erase_ae u,q] with z g q
  rw [g]
  by_cases h : z ∈ Mild.marked slots
  · rw [indicator_of_mem h,indicator_of_mem h,q]
  rw [indicator_of_notMem h,indicator_of_notMem h]

theorem density (g : RadialTrial χ) (t : ℝ) :
    (trial g).test.density t = erase (g.test.density t) := by
  apply Lp.ext
  have h := (trial g).test.density_ae t
  rw [cut_eval] at h
  exact h.trans (erased _ (g.test.density_ae t)).symm

theorem discrepancy (f : ℝ → Total) (χ : Weight) (t : ℝ) :
    Angular.discrepancy (fun r => erase (f r)) (cut χ) t =ᵐ[ν]
      (Mild.marked slots).indicator (Angular.discrepancy f χ t) := by
  rw [Angular.discrepancy,Angular.discrepancy,cut_eval,cut_sub]
  exact (erase_ae _).sub EventuallyEq.rfl

theorem Independent.residual (d : Independent G) (g : RadialTrial χ)
    (a : Source q T ρ M N P G) (b : Source q T ρ M N P (trim G)) (t : ℝ)
    (e : Bound (Angular.collision a t (g.test.density t) - timeSlope χ t) η) :
    Bound (Angular.collision b t ((trial g).test.density t) - timeSlope (cut χ) t) η := by
  rw [density g,cut_slope]
  have u := bound e
  rw [cut_sub] at u
  exact u.congr ((d.collision a b t _).symm.sub EventuallyEq.rfl)

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
