/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthLoad

/-! # Localized pressure control near the outer interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- On a shrinking neighbourhood the mollified pressure sees only the
outer jump. Its transition coefficient θ(1−θ)/2 is at most 1/8. -/
theorem edge (J : Gaps u) {p : Space} (hp : p ∈ frontier (outsideRegion v))
    {B : ℝ} (b : J.G p < B) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ x ∈ closedBall p r,
      J.pressure r x ≤ 28.8 + B/8 := by
  have k : p ∉ closure (inside v) := by
    intro e
    have a := v.v.nested e
    exact hp.2 (v.v.dom.oo.interior_eq.symm ▸ a)
  have h : {y | J.G y < B} ∩ (closure (inside v))ᶜ ∈ 𝓝 p :=
    inter_mem ((isOpen_lt J.last.smooth.continuous continuous_const).mem_nhds b)
      (isClosed_closure.isOpen_compl.mem_nhds k)
  obtain ⟨δ,t,l⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,half_pos t,?_⟩
  intro r hr x hx
  have a (y) (hy : y ∈ ball x r) : J.G y < B ∧ y ∉ closure (inside v) :=
    l (mem_ball.mpr ((dist_triangle y x p).trans_lt
      (by linarith only [mem_ball.mp hy,mem_closedBall.mp hx,hr.2])))
  have no : fraction r (inside v) x = 0 :=
    fraction_outside hr.1 v.v.dom.oi.measurableSet (fun y z e => (a y z).2 (subset_closure e))
  obtain ⟨A,_,f⟩ := J.last.uniform
  have g := f A le_rfl
  have j : scalar r J.G x ≤ B := by
    have w := integral_mono (g.integrable hr.1 x) ((Mollifier.shift hr.1 x).const_mul B)
      (show (fun y => J.G y * Mollifier.density r (x-y)) ≤
        (fun y => B * Mollifier.density r (x-y)) from by
        intro y
        by_cases hy : y ∈ ball x r
        · exact mul_le_mul_of_nonneg_right (a y hy).1.le (Mollifier.nonneg hr.1 _)
        simp only [Mollifier.zero hr.1 (show r ≤ ‖x-y‖ by
          rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt hy),mul_zero,le_refl])
    rwa [integral_const_mul,integral_sub_left_eq_self,probability hr.1,mul_one] at w
  let y := fraction r (outsideRegion v) x
  have l₀ : y ≤ 1 := (Mollifier.range hr.1 _ _).2
  have tr : y * (1-y) * scalar r J.G x ≤ B / 4 := by
    have c : y * (1-y) ≤ 1/4 := by nlinarith only [sq_nonneg (y - 1/2)]
    linarith only [j,mul_le_mul_of_nonneg_right c (g.bounds hr.1 x).1]
  rw [Gaps.pressure,trial,transition,no]
  simp only [zero_mul,zero_add,sub_zero,transition]
  unfold y at *
  linarith only [l₀,tr]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
