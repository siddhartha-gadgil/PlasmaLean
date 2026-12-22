/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallUniformRoot
public import PlasmaLean.Design.CircularWallHeightExtend
public import PlasmaLean.Design.CircularWallHeightSlab
public import PlasmaLean.Design.CircularWallTubeCover
public import PlasmaLean.Design.CircularWallCoreMotion

/-! # Compatible smooth paths automatically give common graph domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
namespace CurvedFace

theorem smooth_graph (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ) :
    ∃ h : Plane → ℝ → ℝ, GraphHeight i h ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ),
      Φ s '' range i.toTestFace.map = range (fun q => i.tube (h q s,q)) := by
  obtain ⟨δ,pd,cf⟩ := i.height_slab m
  obtain ⟨h,ch,hz,eq⟩ := height_extend pd cf (fun q => (i.closest_local m q).2.1)
  have near : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ q, h q s = i.closestHeight Φ q s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0:ℝ) (half_pos pd))] with s hs
    exact eq s (by simpa [mem_closedBall,Real.dist_eq] using hs)
  have per : ∀ᶠ s in 𝓝[≠] (0:ℝ), i.Descends (fun q => h q s) := by
    filter_upwards [near] with s hs p q e
    change h p s = h q s
    rw [hs,hs]
    exact i.closest_descends Φ s p q e
  refine ⟨h,⟨ch,hz,per⟩,?_⟩
  obtain ⟨d,p,root⟩ := i.uniform_root m
  filter_upwards [near,root.filter_mono nhdsWithin_le_nhds,i.graph_small ch hz per p,
    (i.tube_cover m p).filter_mono nhdsWithin_le_nhds] with s hs rs sm cover
  apply Subset.antisymm
  · intro y hy
    obtain ⟨⟨r,q⟩,hr,rfl⟩ := cover hy
    have e := (rs q r hr).mp hy
    exact ⟨q,by dsimp; rw [hs,← e]⟩
  · rintro _ ⟨q,rfl⟩
    exact (rs q _ (sm q)).mpr (hs q)

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
