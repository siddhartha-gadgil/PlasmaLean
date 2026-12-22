/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReadable

/-! # Periodicity of the local normal coordinate condition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology


namespace CurvedFace
variable (i : CurvedFace)

private theorem map_period (p : Plane) (hp : p = (2*π,0) ∨ p = (0,2*π)) :
    Function.Periodic i.toTestFace.map p := by
  rcases hp with rfl|rfl
  · exact i.emb.periodicTorus.torusMap_add_θ
  · exact i.emb.periodicTorus.torusMap_add_φ

theorem tube_per (p : Plane) (hp : p = (2*π,0) ∨ p = (0,2*π)) :
    Function.Periodic i.tube (0,p) := by
  rintro ⟨t,q⟩
  have e := i.map_period p hp
  simp [tube,ray,e q,i.per p e q]

private theorem readable_shift {a d : ℝ} {q p : Plane} {x : Perturbation}
    (fm : Function.Periodic i.toTestFace.map p) (ft : Function.Periodic i.tube (0,p))
    (h : i.readable a d q x) : i.readable a d (q+p) x := by
  have e : fderiv ℝ i.toTestFace.map (q+p) = fderiv ℝ i.toTestFace.map q := by
    rw [← fderiv_comp_add_right,funext fm]
  unfold readable
  rw [e,fm q]
  obtain ⟨D,ad,right,dist,ht,rad,bd⟩ := h
  refine ⟨fun y => D y + (0,p),ad.add analyticAt_const,?_,?_,?_,?_,?_⟩
  · filter_upwards [right] with y hy
    rw [ft,hy]
  · rw [show ((0:ℝ),q+p) = ((0:ℝ),q) + (0,p) by simp [Prod.mk_add_mk],
      dist_add_right]
    exact dist
  · simpa using ht
  · rw [fderiv_add_const]
    exact rad
  · rw [fderiv_add_const]
    exact bd

theorem readable_per (a d : ℝ) (p : Plane) (hp : p = (2*π,0) ∨ p = (0,2*π))
    (q : Plane) (x : Perturbation) : i.readable a d (q+p) x ↔ i.readable a d q x := by
  have fm := i.map_period p hp
  have ft := i.tube_per p hp
  refine ⟨fun h => ?_,i.readable_shift fm ft⟩
  have neg : Function.Periodic i.tube (0,-p) := by
    simpa [Prod.neg_mk] using ft.neg
  simpa using i.readable_shift fm.neg neg h

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
