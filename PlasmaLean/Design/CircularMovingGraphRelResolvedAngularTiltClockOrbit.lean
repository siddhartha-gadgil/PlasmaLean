/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockSlots

/-! # Advection continuity when the six species run on separate clocks -/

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

variable {r : Preparation} {c e R C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} (l : SpatialLaunch x e R C K Ω W)
  {I : Space → Space} {η : ℝ}

theorem angular_rescale (x : Zone r c 1) (e : ℝ) (W : Data)
    (α : Fin 6 → ℝ) (t : ℝ) (z : Phase) :
    angular x e W (fun i r => α i/r^3) t z =
      angular x e W (fun _ r => 1/r^3) (α z.2.1*t) z := by
  rcases z with ⟨z,i,p⟩
  rw [angular_formula,angular_formula]
  dsimp only
  have u (a : ℝ) : -(a * (α i / ‖p‖^3))*t = -(a * (1 / ‖p‖^3))*(α i*t) := by ring
  rw [u,u]

theorem advect_rescale (x : Zone r c 1) (e : ℝ) (W : Data)
    (α : Fin 6 → ℝ) (t : ℝ) (D H : Space → Space) (z : Phase) :
    advect e D H (angular x e W (fun i r => α i/r^3) t) z =
      advect e D H (angular x e W (fun _ r => 1/r^3) (α z.2.1*t)) z := by
  have h : slot (angular x e W (fun i r => α i/r^3) t) z.2.1 =
      slot (angular x e W (fun _ r => 1/r^3) (α z.2.1*t)) z.2.1 :=
    funext fun y => angular_rescale x e W α t (y.1,z.2.1,y.2)
  rw [advect,advect,derivative,derivative,h]

include l in
theorem static_six (i : Continuous I) (p : 0 < η) :
    ∃ τ > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ j, 0 ≤ α j) →
      ∀ t ≥ (0:ℝ), six α * t ≤ τ →
      let X := angular x e W (fun j r => α j/r^3) t
      Bound (X - launch x e W) η ∧
      Bound (advect e 0 I X - advect e 0 I (launch x e W)) η := by
  have u : ∀ _ : Fin 6, (0:ℝ) ≤ 1 := fun _ => zero_le_one
  have b : 0 < η/6 := by positivity
  obtain ⟨τ,q,k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((static_near l u i b).and (angular_near l u b))
  refine ⟨τ,q,?_⟩
  intro α hp t ht h X
  let Y := fun j => angular x e W (fun _ r => 1/r^3) (α j*t)
  have a (j : Fin 6) : Bound (advect e 0 I (Y j) - advect e 0 I (launch x e W)) (η/6) ∧
      Bound (Y j - launch x e W) (η/6) := by
    rcases (mul_nonneg (hp j) ht).eq_or_lt with v|v
    · have z : Bound 0 (η/6) := ⟨MemLp.zero, by simpa [size] using b.le⟩
      simp only [Y,← v,angular_zero,sub_self,z,and_self]
    exact k (show α j*t ∈ Ioc (0:ℝ) τ from
      ⟨v,(mul_le_mul_of_nonneg_right (six_slot α j) ht).trans h⟩)
  refine ⟨Bound.separate (fun j => Y j - launch x e W) (fun j => (a j).2) ?_,
    Bound.separate (fun j => advect e 0 I (Y j) - advect e 0 I (launch x e W))
      (fun j => (a j).1) ?_⟩
  · exact fun z => congrArg (· - launch x e W z) (angular_rescale x e W α t z)
  exact fun z => congrArg (· - advect e 0 I (launch x e W) z) (advect_rescale x e W α t 0 I z)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
