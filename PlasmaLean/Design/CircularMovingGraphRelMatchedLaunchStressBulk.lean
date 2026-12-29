/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressRows

/-! # Uniform comparison with both sharp phases and with the exterior vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

open scoped Classical
/-- The two original density multipliers in reference coordinates. -/
def step (v : Device τ β) (x : Space) : ℝ :=
  if x ∈ inside v then 1 else if x ∈ outsideRegion v then 0.9 else 0

theorem locally_constant (p : 0 < w) (l : 0 < L)
    (off : x ∉ thickening w (expand L (faces v))) {O : Set Space}
    (i : frontier O ⊆ faces v) :
    ∀ y ∈ ball x w, L⁻¹ • y ∈ O ↔ L⁻¹ • x ∈ O := by
  let A := expand L O
  have a : ball x w ⊆ interior A ∪ (closure A)ᶜ := by
    intro y hy
    by_cases m : y ∈ closure A
    · left
      by_contra n
      have z : y ∈ expand L (frontier O) := expand_frontier l O ▸
        (show y ∈ frontier (expand L O) from ⟨m,n⟩)
      exact off (mem_thickening_iff.mpr ⟨y,i z,by rwa [dist_comm]⟩)
    exact Or.inr m
  have d := disjoint_left.mpr (show ∀ ⦃y⦄, y ∈ interior A → y ∈ (closure A)ᶜ → False from
    fun _ m n => n (subset_closure (interior_subset m)))
  intro y hy
  change y ∈ A ↔ x ∈ A
  rcases (convex_ball x w).isPreconnected.subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl d a with m | m
  · exact iff_of_true (interior_subset (m hy)) (interior_subset (m (mem_ball_self p)))
  exact iff_of_false (fun t => m hy (subset_closure t))
    (fun t => m (mem_ball_self p) (subset_closure t))

theorem off_cases (J : Gaps u) (S : Space → Space →ₗ[ℝ] Space)
    (p : 0 < w) (l : 0 < L) (off : x ∉ thickening w (expand L (faces v))) :
    Bulk ((J.input S).dilate L) w 32 28.8 x (step v (L⁻¹ • x)) ∨
      (x ∉ gas v w L ∧ step v (L⁻¹ • x) = 0) := by
  have a := locally_constant p l off (O:=inside v) subset_union_left
  have b := locally_constant p l off (O:=outsideRegion v) subset_union_right
  by_cases i : L⁻¹ • x ∈ inside v
  · exact Or.inl (Or.inl ⟨fun _ t => (a _ t).mpr i,by simp [step,i]⟩)
  by_cases o : L⁻¹ • x ∈ outsideRegion v
  · exact Or.inl (Or.inr ⟨fun _ t => ⟨(b _ t).mpr o,fun n => i ((a _ t).mp n)⟩,
      by norm_num [step,i,o]⟩)
  refine Or.inr ⟨?_,by simp [step,i,o]⟩
  intro h
  obtain ⟨y,m,d⟩ := mem_thickening_iff.mp h
  exact o ((b y (by rwa [mem_ball,dist_comm])).mp m)

/-- The comparison includes the points on the outer edges of the open
current layers. The density error vanishes wherever the stress correction
vanishes outside those layers. -/
theorem off_agreement (h : LaunchResult J z q w L Rₘ C K D S)
    (p : 0 < w) (l : 0 < L) (j : 0 < D)
    (off : x ∉ thickening w (expand L (faces v))) :
    (∀ y, |launch z q (J.state w L S) (x,y) - distribution z (step v (L⁻¹ • x)) y| ≤ D*(w/L)) ∧
    (S (L⁻¹ • x) = 0 → ∀ y,
      launch z q (J.state w L S) (x,y) = distribution z (step v (L⁻¹ • x)) y) := by
  rcases off_cases J S p l off with g|⟨n,g⟩
  · exact h.bulk _ _ g
  obtain ⟨d,_⟩ := h.seeds
  have m (y : PhasePoint) : launch z q (J.state w L S) (x,y) = distribution z (step v (L⁻¹ • x)) y := by
    simp only [g,distribution,zero_mul]
    exact Classical.byContradiction fun t => n (d.support _ t).1
  exact ⟨fun y => by rw [m,sub_self,abs_zero]; exact (mul_pos j (div_pos p l)).le,fun _ => m⟩

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
