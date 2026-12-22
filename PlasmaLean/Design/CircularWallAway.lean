/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrientedEndpoints

/-! # Core membership away from a displaced torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist



open PhaseData Metric Topology

theorem core_segment {R z : ℝ → ℝ → ℝ} (Φ : Space ≃ₜ Space) {S : Set Space}
    (path : IsPathConnected S) (off : Disjoint S (Φ '' range (torusMap R z)))
    {x y : Space} (hx : x ∈ S) (hy : y ∈ S) :
    x ∈ Φ '' core R z ↔ y ∈ Φ '' core R z := by
  have sub : Φ.symm '' S ⊆ (range (torusMap R z))ᶜ := by
    rintro _ ⟨u,hu,rfl⟩ h
    exact Set.disjoint_left.mp off hu ⟨Φ.symm u,h,Φ.apply_symm_apply u⟩
  have j := ((path.joinedIn x hx y hy).map Φ.symm.continuous.continuousOn).mono sub
  have eq (p : Space) : p ∈ Φ '' core R z ↔ Φ.symm p ∈ core R z := by
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa using hu
    · intro hp
      exact ⟨_,hp,Φ.apply_symm_apply p⟩
  rw [eq,eq]
  exact ⟨fun h => JoinedIn.trans h j,fun h => JoinedIn.trans h j.symm⟩

theorem away_core {R z : ℝ → ℝ → ℝ} {U : Set Space} (emb : EmbeddedTorus R z)
    (near : ∀ x ∈ range (torusMap R z), U ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Φ : Space ≃ₜ Space, (∀ x, dist (Φ x) x < ε) →
      ∀ y ∉ U, (y ∈ Φ '' core R z ↔ y ∈ core R z) := by
  obtain ⟨r,pr,inc⟩ := emb.periodicTorus.isCompact_range_torusMap.exists_thickening_subset_open
    isOpen_interior (show range (torusMap R z) ⊆ interior U from
      fun x hx => mem_interior_iff_mem_nhds.mpr (near x hx))
  refine ⟨r,pr,?_⟩
  intro Φ close y out
  have path := (convex_ball y r).isPathConnected ⟨y,mem_ball_self pr⟩
  have off : Disjoint (ball y r) ((Homeomorph.refl Space) '' range (torusMap R z)) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨x,mx,rfl⟩
    exact out (interior_subset (inc (mem_thickening_iff.mpr ⟨x,mx,by
      rw [dist_comm]; exact hx⟩)))
  have h : Φ.symm y ∈ ball y r := by
    rw [mem_ball,dist_comm]
    simpa using close (Φ.symm y)
  have e := core_segment _ path off h (mem_ball_self pr)
  have eq : Φ.symm y ∈ core R z ↔ y ∈ core R z := by simpa using e
  rw [← eq]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro hy
    exact ⟨_,hy,Φ.apply_symm_apply y⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
