/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSecant

/-! # Continuous power slopes on compact cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {x : E} {g : ℝ → E → B}
variable {d : ℝ × Space}


theorem continuous_integral {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] {K : Set E}
    {Y : ℝ → E → ℝ} (k : IsCompact K) (v : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContinuousAt (Function.uncurry Y) z) :
    ContinuousAt (fun s => ∫ x, Y s x ∂ν) 0 := by
  let S := {z | ContinuousAt (Function.uncurry Y) z}
  have e : {(0:ℝ)} ×ˢ K ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,W,u,_,a,l,y⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior e
  obtain ⟨r,p,i⟩ := nhds_basis_closedBall.mem_iff.mp (u.mem_nhds (a (mem_singleton _)))
  have b (s) (hs : s ∈ closedBall (0:ℝ) r) (x) (hx : x ∈ K) :
      ContinuousAt (Function.uncurry Y) (s,x) :=
    (show interior S ⊆ S from interior_subset) (@y (s,x) ⟨i hs,l hx⟩)
  have f : ContinuousOn (Function.uncurry Y) (closedBall (0:ℝ) r ×ˢ K) :=
    fun _ hz => (b _ hz.1 _ hz.2).continuousWithinAt
  obtain ⟨B,m⟩ := ((isCompact_closedBall (0:ℝ) r).prod k).exists_bound_of_continuousOn f
  refine continuousAt_of_dominated (bound:=fun _ => B) ?_ ?_ (integrable_const B) ?_
  · filter_upwards [closedBall_mem_nhds _ p] with s hs
    have c : ContinuousOn (Y s) K := fun x hx =>
      ((b _ hs _ hx).comp (x:=x) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    rw [← Measure.restrict_eq_self_of_ae_mem v]
    exact (c.integrableOn_compact k).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds _ p] with s hs
    exact v.mono fun x hx => m (s,x) ⟨hs,hx⟩
  filter_upwards [v] with x hx
  exact (h x hx).self_of_nhds.comp (x:=(0:ℝ))
    (show ContinuousAt (fun t => (t,x)) (0:ℝ) from (continuous_id.prodMk continuous_const).continuousAt)

theorem continuous_cell {Y : ℝ → Plane → ℝ}
    (h : ∀ x, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContinuousAt (Function.uncurry Y) z) :
    ContinuousAt (fun s => ∫ x, Y s x ∂cellMeasure) 0 := by
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have i : ∀ᵐ y ∂cellMeasure, y ∈ K := by
    rw [cellMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with x hx
    exact ⟨Ioc_subset_Icc_self hx.1,Ioc_subset_Icc_self hx.2⟩
  exact continuous_integral (isCompact_Icc.prod isCompact_Icc) i (fun _ _ => h _)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
