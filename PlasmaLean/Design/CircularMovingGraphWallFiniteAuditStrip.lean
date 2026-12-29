/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditTube

/-! # Uniform radius of the corrected normal coordinates -/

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

namespace Audit
open FiniteLift WallVacuum

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {O W : Set Space} {a d : ℝ}

/-- The zero-section cell covers the entire tube, since the normal descends. -/
theorem tube_cell' (Ψ : Space ≃ₜ Space) (i : CurvedFace) (p : Plane) :
    ∃ q ∈ angularCell, ∀ r, tube Ψ i (r,q) = tube Ψ i (r,p) := by
  obtain ⟨q,hq,he⟩ := i.tube_cell 0 p
  have ep : i.toTestFace.map q = i.toTestFace.map p := by
    simpa [CurvedFace.tube,CurvedFace.ray] using he
  refine ⟨q,hq,fun r => ?_⟩
  simp only [tube,movedPoint,ep,movedNormal_descends Ψ i q p ep]

/-- Normal distance and footpoint are unique up to the torus periods. -/
def Separated (Ψ : Space ≃ₜ Space) (i : CurvedFace) (a : ℝ) : Prop :=
  ∀ r s : ℝ, |r| < a → |s| < a → ∀ q p : Plane,
    tube Ψ i (r,q) = tube Ψ i (s,p) → r = s ∧ i.toTestFace.map q = i.toTestFace.map p

/-- The corrected normal coordinates have a uniform injectivity radius. -/
theorem separated (h : RegularMove Ψ) (i : CurvedFace) : ∃ a > 0, Separated Ψ i a := by
  have shift (q p) (e : tube Ψ i (0,q) = tube Ψ i (0,p)) :
      ∃ d : Plane, q+d=p ∧ ∀ t z, tube Ψ i (t,z+d) = tube Ψ i (t,z) := by
    rw [tube_zero,tube_zero] at e
    obtain ⟨m,n,eq⟩ := i.emb.injective q p (Ψ.injective e)
    let d : Plane := (2*π*m,2*π*n)
    have per (z) : i.toTestFace.map (z+d) = i.toTestFace.map z :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
    refine ⟨d,eq.symm,?_⟩
    intro t z
    simp only [tube,movedPoint,per,movedNormal_descends Ψ i _ _ (per z)]
  obtain ⟨a,pa,sep⟩ := uniform_separation (tube_smooth h i).continuous
    (fun p => (tube_patch h i p).1) shift
  refine ⟨a,pa,?_⟩
  intro r s hr hs q p eq
  obtain ⟨x,hx,ex⟩ := tube_cell' Ψ i q
  obtain ⟨y,hy,ey⟩ := tube_cell' Ψ i p
  obtain ⟨e,hp⟩ := sep r s hr hs x hx y hy ((ex _).trans (eq.trans (ey _).symm))
  have ep := (ex 0).symm.trans (hp.trans (ey 0))
  rw [tube_zero,tube_zero] at ep
  exact ⟨e,Ψ.injective ep⟩

/-- A smooth inverse is needed only locally, so no angular branch is fixed globally. -/
def patches (Ψ : Space ≃ₜ Space) (i : CurvedFace) (a : ℝ) : Set Space :=
  {y | ∃ T : Space → BoxPoint, ContDiffAt ℝ 2 T y ∧
    ∀ᶠ z in 𝓝 y, |(T z).1| < a ∧ tube Ψ i (T z) = z}

/-- For every positive radius these local charts cover the sheet by open sets. -/
theorem sheet_patches (h : RegularMove Ψ) (i : CurvedFace) (pa : 0 < a) :
    range (movedPoint Ψ i) ⊆ interior (patches Ψ i a) := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨T,c,e,hi⟩ := (tube_patch h i p).2
  have he : ∀ᶠ z in 𝓝 (movedPoint Ψ i p), |(T z).1| < a ∧ tube Ψ i (T z) = z :=
    (c.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [e] using pa))).and hi
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [c.eventually (by norm_num),eventually_eventually_nhds.mpr he] with y cy hy
  exact ⟨T,cy,hy⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
