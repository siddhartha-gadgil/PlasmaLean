/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonDevice

/-! # Uniform short-time bounds at all labels in a compact material cell -/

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

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact set of initial labels suffices. No convexity or connectedness
of that set is needed for a time estimate. -/
theorem short {F : ℝ × Space → E} (c : IsCompact D)
    (d : ∀ x ∈ D, ContDiffAt ℝ 1 F (0,x)) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ D,
      ‖F (t,x)‖ ≤ C ∧ ‖F (t,x) - F (0,x)‖ ≤ C*|t| := by
  let U := {z | ContDiffAt ℝ 1 F z}
  have f : ({0} : Set ℝ) ×ˢ D ⊆ interior U := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    obtain rfl := mem_singleton_iff.mp hs
    apply mem_interior_iff_mem_nhds.mpr
    exact (d x hx).eventually (by norm_num)
  obtain ⟨V,W,o,_,m,n,b⟩ := generalized_tube_lemma isCompact_singleton c
    isOpen_interior f
  obtain ⟨r,p,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (m (mem_singleton _)))
  have q : ∀ z ∈ closedBall (0:ℝ) r ×ˢ D, ContDiffAt ℝ 1 F z :=
    fun _ hz => interior_subset (b (prod_mono h n hz))
  have comp := (isCompact_closedBall (0:ℝ) r).prod c
  obtain ⟨M,a⟩ := comp.exists_bound_of_continuousOn (f:=F)
    (fun z hz => (q z hz).continuousAt.continuousWithinAt)
  obtain ⟨K,l⟩ := comp.exists_bound_of_continuousOn (f:=fderiv ℝ F)
    (fun z hz => ((q z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  refine ⟨max (max K M) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [closedBall_mem_nhds (0:ℝ) p] with t ht
  intro x hx
  refine ⟨(a (t,x) ⟨ht,hx⟩).trans ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  have s : closedBall (0:ℝ) r ×ˢ ({x} : Set Space) ⊆ closedBall 0 r ×ˢ D :=
    prod_mono Subset.rfl (singleton_subset_iff.mpr hx)
  have u := (convex_closedBall (0:ℝ) r).prod (convex_singleton x)
  have v := u.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=F) (C:=max (max K M) 1)
    (fun _ e => (q _ (s e)).differentiableAt (by norm_num))
    (fun _ e => (l _ (s e)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (x:=(0,x)) (y:=(t,x)) ⟨mem_closedBall_self p.le,mem_singleton _⟩ ⟨ht,mem_singleton _⟩
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
    Real.norm_eq_abs,max_eq_left (abs_nonneg t)] using v

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
