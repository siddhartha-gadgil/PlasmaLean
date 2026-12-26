/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBoundedEnergy
public import PlasmaLean.Design.CircularMovingExteriorEnergy
public import PlasmaLean.Design.CircularMovingShapeSymmetryRows

/-! # Magnetic energy in the two pressure rows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace


namespace ShapeDerivative
variable {i o : CurvedFace} {h k g l : AnglePoint → ℝ}

def magnetic (b : ShapeDerivative i o g l) (a : ShapeDerivative i o h k) : ℝ :=
  (∫ x in core i.R i.z, ⟪b.innerSide.Y x,a.innerSide.Y x⟫) +
  (∫ x in core o.R o.z \ core i.R i.z, ⟪b.shell.Y x,a.shell.Y x⟫) +
  (∫ x in (core o.R o.z)ᶜ, ⟪b.outside.Y x,a.outside.Y x⟫)

theorem magnetic_nonneg (a : ShapeDerivative i o h k) : 0 ≤ a.magnetic a := by
  unfold magnetic
  exact add_nonneg (add_nonneg (integral_nonneg fun _ => real_inner_self_nonneg)
    (integral_nonneg fun _ => real_inner_self_nonneg)) (integral_nonneg fun _ => real_inner_self_nonneg)

theorem pairing_energy (a : ShapeDerivative i o h k) (b : ShapeDerivative i o g l)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    b.pairing h k = -b.magnetic a - normalWork i h g - normalWork o k l := by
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
  rw [pairing,a.first.work b.shell m₁,a.innerTrace.work b.innerSide ri,
    a.outerTrace.work b.outside so,a.second.work b.shell m₂,magnetic,
    core_energy i oi axis ci, shell_energy i o oi oo axis ci co nest,
    exterior_energy o oo (nest (subset_closure axis)) co _ _ b.finite a.finite]
  ring

end ShapeDerivative

end PlasmaLean.Circular.CoilControl.SmoothBoundary
