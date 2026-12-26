/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapePressure

/-! # The shell test in the angles of the intermediate field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



open SmoothBoundary


theorem shell_test (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {h k : Label} (a : ShapeDerivative i o h k) (zero : k = 0)
    (fixed : SmoothBoundary.flux o a.shell.Y = 0)
    (gone : ∀ q, a.outside.Y (o.toTestFace.map q) = 0)
    {T : Map3} {Z : Plane → Plane} (lab : ∀ q, o.toTestFace.map (Z q) = T q)
    {r : Label} (row : r = shapeRow o k a.shell.Y a.outside.Y) :
    VacuumField (i.annulus o) a.shell.Y ∧
    (∀ q, DifferentiableAt ℝ a.shell.u (T q)) ∧
    (∀ q, a.shell.Y (T q) = gradient a.shell.u (T q)) ∧
    (∀ q, ⟪a.shell.Y (o.toTestFace.map q),o.N q⟫ = 0) ∧
    (∀ q, ⟪a.shell.Y (T q),o.X (T q)⟫ = -r (Z q)) ∧
    ∀ q, fderiv ℝ (i.fluxWeight*h) q (i.ω,1) =
      i.area q * ⟪a.shell.Y (i.toTestFace.map q),i.N q⟫ := by
  have cover : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have bnd (q) : T q ∈ closure (core o.R o.z) \ core i.R i.z := by
    rw [← lab q]
    exact ⟨cover (mem_range_self _),fun hx =>
      pathComponentIn_subset (nest (subset_closure hx)) (mem_range_self _)⟩
  refine ⟨a.shell.vacuum (i.annulus_open o) (fun x hx =>
    ⟨subset_closure hx.1,fun h => hx.2 (subset_closure h)⟩),
    fun q => a.shell.cu.differentiable one_ne_zero _,?_,?_,?_,?_⟩
  · intro q
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left]
    exact (a.shell.grad _ (bnd q) v).symm
  · intro q
    exact (mul_eq_zero.mp (congrFun fixed q)).resolve_left (jac_positive o.toClockFace q).ne'
  · intro q
    rw [← lab q,row]
    simp [shapeRow,gone,zero]
  · intro q
    exact (congrFun a.first.outer_flux q).symm

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
