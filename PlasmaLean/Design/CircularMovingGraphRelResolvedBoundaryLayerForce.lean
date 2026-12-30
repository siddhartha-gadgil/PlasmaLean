/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerStatic

/-! # Uniform bounds for advection by a local Maxwell perturbation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {D H : ℕ → Flight.Field} {I : Space → Space} {η : ℝ} {γ : ℕ → ℝ}
    {α : Fin 6 → ℝ} {ψ : Phase → ℝ}

variable {r : Preparation} {c e R C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} (l : SpatialLaunch x e R C K Ω W)
  (hp : ∀ i, 0 ≤ α i)
include l

theorem uniform_force (i : Continuous I) :
    ∃ A : ℝ, ∃ δ > (0:ℝ), ∃ k > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ u : ℝ, 0 < u →
    ∀ D H : Space → Space, Continuous D → Continuous H →
    fieldError D H I A ≤ δ →
      let X := angular x e W (fun i r => α i/r^3) u
      Bound (X - launch x e W) k ∧
      Bound (advect e D H X - advect e 0 I (launch x e W)) k := by
  obtain ⟨A,_,a⟩ := angular_cylinder l
  obtain ⟨B,_,b⟩ := derivative_uniform l
  obtain ⟨δ,q,j⟩ := advect_near e A R B i zero_lt_one
  obtain ⟨k,h,u⟩ := uniform_static l i
  refine ⟨A+1,δ,q,1+k,by positivity,?_⟩
  intro α p t r D H d v m X
  obtain ⟨f,g⟩ := u α p t r
  have w := j D H d v m X (angular_test l p r)
    (fun z y => (a _ _ z y).2) (b α p t r.le)
  refine ⟨f.mono (le_add_of_nonneg_left zero_le_one),?_⟩
  simpa only [X,sub_add_sub_cancel] using w.add g

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
