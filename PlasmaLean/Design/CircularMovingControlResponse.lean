/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEstimatedEquilibrium

/-! # From a normalized field variation to a physical pressure response -/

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


theorem control_response {g r : Label} (cg : Continuous g) (cr : Continuous r)
    {l : ℝ} (pl : 0 < l) (A : Space → Space)
    (row : ∀ z, r z = ⟪(l⁻¹ • A) (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫ -
      ⟪(0 : Space → Space) (i.toTestFace.map z),i.X (i.toTestFace.map z)⟫) :
    i.pressureResponse g A = l * weightedRow i g r := by
  let f := fun z => i.area z * g z * r z
  have cf : Continuous f := ((jac_cont i.toClockFace).mul cg).mul cr
  have e : (fun z => i.area z * g z * ⟪A (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫) =
      fun z => l * f z := by
    funext z
    simp only [f,row,Pi.smul_apply,Pi.zero_apply,inner_zero_left,sub_zero,real_inner_smul_left]
    field_simp
  change SmoothBoundary.cell (fun z =>
    i.area z * g z * ⟪A (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫) = _
  rw [e,cell_eq (show Continuous (fun z => l * f z) from continuous_const.mul cf),integral_const_mul]
  rfl

theorem correction_work (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core o.R o.z) (cp : IsCompact (closure (core o.R o.z)))
    {g : Label} (cg : ContDiff ℝ 2 g) (pg : SmoothBoundary.Periodic g)
    (a : HarmonicSide (core o.R o.z)ᶜ) (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (tr : ShapeTrace o o.Y g a.Y) {y u v : Space} (hy : y ∉ closure (core o.R o.z))
    {b : ShellL2 (core o.R o.z)ᶜ} (weak : o.WeakCorrection μ y u v b)
    (c : Correction o μ y u v) :
    o.pressureResponse g (dipole μ y u v) - ⟪b,ma.toLp a.Y⟫ =
      o.pressureResponse g (dipole μ y u v + c.b.Y) :=
  (o.weak_adjoint oo axis cp cg pg a ma tr hy weak).trans
    (o.adjoint_formula oo axis cp cg pg a ma tr c hy).symm

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
