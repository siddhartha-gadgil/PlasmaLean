/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthKernel

/-! # A smooth transition across a prescribed compact buffer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth


open Mollifier
variable {f : Space → ℝ} {K U : Set Space} {M R r : ℝ}


variable {x : Space} {w : ℝ}

def strip (K : Set Space) (r w : ℝ) : Set Space :=
  cthickening (w+2*r) K \ thickening (w-r) K

def barrierAt (K : Set Space) (r w : ℝ) (x : Space) :=
  1 - Mollifier.fraction r (thickening w K) x

theorem strip_compact (k : IsCompact K) (r w : ℝ) : IsCompact (strip K r w) :=
  k.cthickening.diff isOpen_thickening

theorem barrierAt_zero (p : 0 < r) (n : x ∈ thickening (w-r) K) :
    barrierAt K r w =ᶠ[𝓝 x] 0 := by
  filter_upwards [isOpen_thickening.mem_nhds n] with y j
  obtain ⟨z,m,e⟩ := mem_thickening_iff.mp j
  have h : ball y r ⊆ thickening w K := by
    intro t a
    exact mem_thickening_iff.mpr ⟨z,m,(dist_triangle t y z).trans_lt
      (by linarith only [e,mem_ball.mp a])⟩
  simp only [barrierAt,fraction_inside p h,sub_self,Pi.zero_apply]

theorem barrierAt_one (p : 0 < r) (n : x ∉ thickening (w+2*r) K) :
    barrierAt K r w =ᶠ[𝓝 x] 1 := by
  filter_upwards [ball_mem_nhds x p] with y j
  have h : ball y r ⊆ (thickening w K)ᶜ := by
    intro t a v
    obtain ⟨z,m,e⟩ := mem_thickening_iff.mp v
    refine n (mem_thickening_iff.mpr ⟨z,m,?_⟩)
    have s := mem_ball.mp j
    have u := mem_ball.mp a
    rw [dist_comm] at s u
    linarith only [s,u,e,dist_triangle x y z,dist_triangle y t z]
  simp only [barrierAt,fraction_outside p isOpen_thickening.measurableSet h,sub_zero,
    Pi.one_apply]

theorem barrierAt_flat (k : IsCompact K) (p : 0 < r) (w : ℝ) :
    HasCompactSupport (1-barrierAt K r w) := by
  refine HasCompactSupport.intro (k.cthickening (r:=w+2*r)) ?_
  intro x h
  have g := (barrierAt_one p (w:=w) (x:=x) (K:=K) (fun a => h (thickening_subset_cthickening _ _ a))).eq_of_nhds
  exact sub_eq_zero.mpr g.symm

theorem outside_strip (p : 0 < r) (n : x ∉ strip K r w) :
    barrierAt K r w =ᶠ[𝓝 x] 0 ∨ barrierAt K r w =ᶠ[𝓝 x] 1 := by
  by_cases h : x ∈ thickening (w-r) K
  · exact Or.inl (barrierAt_zero p h)
  exact Or.inr (barrierAt_one p fun j => n ⟨thickening_subset_cthickening _ _ j,h⟩)

theorem strip_grad (p : 0 < r) (n : x ∉ strip K r w) :
    fderiv ℝ (barrierAt K r w) x = 0 := by
  rcases outside_strip p n with h|h <;> rw [h.fderiv_eq (𝕜:=ℝ)] <;> simp

theorem strip_hess (p : 0 < r) (n : x ∉ strip K r w) :
    fderiv ℝ (fderiv ℝ (barrierAt K r w)) x = 0 := by
  rcases outside_strip p n with h|h <;>
    rw [((h.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ))] <;> simp

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
