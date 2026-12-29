/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonTube

/-! # A Lipschitz estimate along uniformly scaled magnetic profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space} {K : Set Space} {x : Space}

variable {w} {D : Set Space}

structure Bounds (w : Device τ b) (D : Set Space) (δ C : ℝ) : Prop where
  pos : 0 < δ
  nonneg : 0 ≤ C
  tube : closedBall (1:ℝ) δ ×ˢ closure D ⊆ valid w
  error : ∀ r ∈ closedBall (1:ℝ) δ, ∀ x ∈ closure D,
    ‖profile w (r,x) - w.v.field w.H x‖ ≤ C * |r-1|

theorem Window.bounds (d : Window w D) : ∃ δ C, Bounds w D δ C := by
  obtain ⟨δ,p,f⟩ := d.tube
  have c : ContinuousOn (fderiv ℝ (profile w)) (closedBall 1 δ ×ˢ closure D) :=
    fun _ h => ((profile_regular (f h)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨C,b⟩ := ((isCompact_closedBall _ _).prod d.compact).exists_bound_of_continuousOn c
  refine ⟨δ,max C 0,p,le_max_right _ _,f,?_⟩
  intro r hr x hx
  have s : closedBall (1:ℝ) δ ×ˢ ({x} : Set Space) ⊆ closedBall 1 δ ×ˢ closure D :=
    prod_mono Subset.rfl (singleton_subset_iff.mpr hx)
  have m := (convex_closedBall (1:ℝ) δ).prod (convex_singleton x)
  have h := m.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=profile w)
    (fun _ h => (profile_regular (f (s h))).differentiableAt (by norm_num))
    (fun _ h => (b _ (s h)).trans (le_max_left C 0))
    (x:=(1,x)) (y:=(r,x)) ⟨mem_closedBall_self p.le,mem_singleton _⟩ ⟨hr,mem_singleton _⟩
  have e : profile w (1,x) = w.v.field w.H x := by simp [profile]
  simpa only [e,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (abs_nonneg (r - 1)),Real.norm_eq_abs] using h

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
