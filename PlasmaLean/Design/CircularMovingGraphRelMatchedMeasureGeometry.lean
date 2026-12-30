/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressFamily
public import PlasmaLean.Design.CircularMovingGraphRelResolvedProfile
public import PlasmaLean.Design.CircularMovingGraphRelResolvedJointRun

/-! # Strict comparison balls for the smoothed launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}

/-- The ball of radius r around b lies outside both current layers. -/
def Clear (v : Device τ β) (w Λ r : ℝ) (b : Space) :=
  b ∉ thickening (w+r) (expand Λ (faces v))

theorem Clear.mono (h : Clear v w Λ r b) {s : ℝ} (i : s ≤ r) :
    Clear v w Λ s b :=
  fun m => h (thickening_mono (add_le_add_right i w) _ m)

theorem Clear.off (h : Clear v w Λ r b) (j : z ∈ ball b r) :
    z ∉ thickening w (expand Λ (faces v)) := by
  intro t
  obtain ⟨y,k,d⟩ := mem_thickening_iff.mp t
  apply h
  refine mem_thickening_iff.mpr ⟨y,k,(dist_triangle b z y).trans_lt ?_⟩
  rw [dist_comm b z,add_comm w]
  exact add_lt_add j d

theorem Clear.same (h : Clear v w Λ r b) (p : 0 < w) (l : 0 < Λ) (j : z ∈ ball b r) :
    LaunchStress.step v (Λ⁻¹ • z) = LaunchStress.step v (Λ⁻¹ • b) := by
  have d : z ∈ ball b (w+r) := ball_subset_ball (le_add_of_nonneg_left p.le) j
  have t {O : Set Space} := LaunchStress.locally_constant (O:=O) (dist_nonneg.trans_lt (mem_ball.mp d)) l h
  have i := t (O:=Mollifier.inside v) subset_union_left z d
  have j := t (O:=outsideRegion v) subset_union_right z d
  unfold LaunchStress.step
  exact if_congr i rfl (if_congr j rfl rfl)

theorem Clear.departure (h : Clear v w Λ r b) (p : 0 < w) (l : 0 < Λ) (j : 0 ≤ r)
    (u : Traces v) : Departure (field v p l) b r 0 := by
  have f := MaxwellGroup.departure_of_curl (a:=b) (R:=r) (C:=0)
    ((physical_smooth v p l).of_le (by simp)) j
    (fun x hx => le_of_eq (norm_eq_zero.mpr (physical_off p l u (h.off hx))))
    ((field_ae v p l).mono fun _ g _ => g)
  simpa using f

theorem Profile.ball_compare (a : Profile J x e w Λ Rₘ C K D S)
    (h : Clear v w Λ r b) (p : 0 < w) (l : 0 < Λ) (d : 0 < D) (j : z ∈ ball b r) :
    (∀ y, |launch x e (J.state w Λ S) (z,y) - distribution x (LaunchStress.step v (Λ⁻¹ • b)) y|
      ≤ D*(w/Λ)) ∧
    (S (Λ⁻¹ • z) = 0 → ∀ y, launch x e (J.state w Λ S) (z,y) =
      distribution x (LaunchStress.step v (Λ⁻¹ • b)) y) := by
  rw [← h.same p l j]
  exact LaunchStress.off_agreement a.result p l d (h.off j)

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
