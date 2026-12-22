/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphEnergy
public import PlasmaLean.Design.CircularWallBulkShell

/-! # Motion of the core without a pointwise fixed axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open PhaseData
namespace CurvedFace

variable (i : CurvedFace) {Φ Ψ : ℝ → Space ≃ₜ Space}

theorem core_motion (h : SmoothPath Φ) (axis : circle 0 ∈ core i.R i.z) :
    ∀ᶠ s in 𝓝 (0:ℝ), Φ s '' core i.R i.z =
      pathComponentIn (Φ s '' range i.toTestFace.map)ᶜ (circle 0) := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have c : Continuous (fun s => (Φ s).symm (circle 0)) :=
    h.backward.continuous.comp (continuous_id.prodMk continuous_const)
  have e : (Φ 0).symm (circle 0) = circle 0 := (Φ 0).symm_apply_eq.mpr (h.start _).symm
  filter_upwards [c.continuousAt.eventually (op.mem_nhds (show (Φ 0).symm (circle 0) ∈
    core i.R i.z from e.symm ▸ axis))] with s hs
  change (Φ s).symm (circle 0) ∈ pathComponentIn (range i.toTestFace.map)ᶜ (circle 0) at hs
  change Φ s '' pathComponentIn (range i.toTestFace.map)ᶜ (circle 0) = _
  rw [← pathComponentIn_congr hs,← (Φ s).image_compl]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have m := JoinedIn.map hx (Φ s).continuous.continuousOn
    rwa [Homeomorph.apply_symm_apply] at m
  · intro x hx
    refine ⟨(Φ s).symm x,?_,(Φ s).apply_symm_apply _⟩
    have m := JoinedIn.map hx (Φ s).symm.continuous.continuousOn
    rwa [Set.image_image, show (fun x => (Φ s).symm (Φ s x)) = id by funext y; simp,
      Set.image_id] at m

theorem graph_core_motion (h : SmoothPath Φ) (axis : circle 0 ∈ core i.R i.z)
    {v : ℝ → Label} (boundary : ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' range i.toTestFace.map =
      range (fun q => i.tube (v s q,q))) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' core i.R i.z = i.graphCore (v s) := by
  filter_upwards [(i.core_motion h axis).filter_mono nhdsWithin_le_nhds,boundary] with s hs b
  rw [hs,b,graphCore]

theorem common_core_motion (h : SmoothPath Φ) (k : SmoothPath Ψ)
    (axis : circle 0 ∈ core i.R i.z)
    (boundary : ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' range i.toTestFace.map = Ψ s '' range i.toTestFace.map) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' core i.R i.z = Ψ s '' core i.R i.z := by
  filter_upwards [(i.core_motion h axis).filter_mono nhdsWithin_le_nhds,
    (i.core_motion k axis).filter_mono nhdsWithin_le_nhds,boundary] with s hs ks b
  rw [hs,ks,b]

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
