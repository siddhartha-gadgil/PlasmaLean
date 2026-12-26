/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetry

/-! # Symmetry of the two pressure rows for inward normal displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace


/-- The three harmonic derivatives at fixed periods. Heights are measured along
the inward normals of the two cores, including on the annulus side. -/
structure ShapeDerivative (i o : CurvedFace) (h k : AnglePoint → ℝ) where
  innerSide : HarmonicSide (closure (core i.R i.z))
  shell : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)
  outside : HarmonicSide (core o.R o.z)ᶜ
  finite : MemLp outside.Y 2 (volume.restrict (core o.R o.z)ᶜ)
  innerTrace : ShapeTrace i i.X h innerSide.Y
  first : ShapeTrace i i.Y h shell.Y
  second : ShapeTrace o o.X k shell.Y
  outerTrace : ShapeTrace o o.Y k outside.Y

def normalWork (i : CurvedFace) (h g : AnglePoint → ℝ) : ℝ :=
  cell (fun q => i.area q * i.jump q * (h q * g q))

namespace ShapeDerivative
variable {i o : CurvedFace} {h k g l : AnglePoint → ℝ}

/-- Outer minus inner magnetic pressure in units of the common field scale
squared divided by permeability. The jump uses the outward ray, hence the
minus signs for the inward normal graph variations. -/
def pairing (b : ShapeDerivative i o g l) (h k : AnglePoint → ℝ) : ℝ :=
  shapeWork i i.Y h b.shell.Y - shapeWork i i.X h b.innerSide.Y - normalWork i h g +
  (shapeWork o o.Y k b.outside.Y - shapeWork o o.X k b.shell.Y - normalWork o k l)

theorem pairing_symm (a : ShapeDerivative i o h k) (b : ShapeDerivative i o g l)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    b.pairing h k = a.pairing g l := by
  have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have so : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ :=
    fun _ hx m => pathComponentIn_subset m hx
  have m₁ : range i.toTestFace.map ⊆ closure (core o.R o.z) \ core i.R i.z :=
    fun _ hx => ⟨subset_closure (nest (ri hx)),fun m => pathComponentIn_subset m hx⟩
  have m₂ : range o.toTestFace.map ⊆ closure (core o.R o.z) \ core i.R i.z :=
    fun _ hx => ⟨ro hx,fun m => so hx (nest (subset_closure m))⟩
  have r₁ := core_reciprocal i oi axis ci a.innerSide b.innerSide
  have r₂ := shell_reciprocal i o oi oo axis ci co nest a.shell b.shell
  have r₃ : greenTrace o a.outside b.outside = greenTrace o b.outside a.outside :=
    reciprocal_on o oo (nest (subset_closure axis)) co a.outside b.outside a.finite b.finite
  have n (j : CurvedFace) (u v : AnglePoint → ℝ) : normalWork j u v = normalWork j v u := by
    unfold normalWork
    simp_rw [mul_comm (u _) (v _)]
  rw [pairing,pairing,a.first.work b.shell m₁,a.innerTrace.work b.innerSide ri,
    a.outerTrace.work b.outside so,a.second.work b.shell m₂,b.first.work a.shell m₁,
    b.innerTrace.work a.innerSide ri,b.outerTrace.work a.outside so,b.second.work a.shell m₂,
    n i h g,n o k l]
  linarith

end ShapeDerivative

end PlasmaLean.Circular.CoilControl.SmoothBoundary
