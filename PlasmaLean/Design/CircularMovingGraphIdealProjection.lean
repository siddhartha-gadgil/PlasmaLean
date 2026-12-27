/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPulledShape
public import PlasmaLean.Design.CircularMovingGraphInteriorFlux
public import PlasmaLean.Design.CircularMovingMagneticEnergy

/-! # Projection of field perturbations onto harmonic shape responses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.LocalEnergy

open CoilControl SmoothBoundary
open scoped RealInnerProductSpace

variable {U D : Set Space} {Q : Space → Space}

def cost (U : Set Space) (Q : Space → Space) : ℝ :=
  ∫ x in U, ⟪Q x,Q x⟫

theorem cost_nonneg (U : Set Space) (Q : Space → Space) : 0 ≤ cost U Q :=
  integral_nonneg fun _ => real_inner_self_nonneg

private theorem cost_eq (m : MemLp Q 2 (volume.restrict U)) :
    cost U Q = ‖m.toLp Q‖^2 := by
  rw [← real_inner_self_eq_norm_sq,shell_inner]
  exact integral_congr_ae (m.coeFn_toLp.mono fun x e => by dsimp only; rw [e])

/-- Matching the gradient tests determines the orthogonal projection, leaving
an exact nonnegative remainder for any other finite-energy realization. -/
theorem project_cost (mu : MeasurableSet U) (sub : U ⊆ D) (a : HarmonicSide D)
    (ma : MemLp a.Y 2 (volume.restrict U)) (m : MemLp Q 2 (volume.restrict U))
    (test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in U, ⟪a.Y x,gradient φ x⟫) = ∫ x in U, ⟪Q x,gradient φ x⟫) :
    cost U Q = cost U a.Y + cost U (Q - a.Y) := by
  have e : gradient a.u =ᵐ[volume.restrict U] a.Y := by
    filter_upwards [ae_restrict_mem mu] with x hx
    exact ext_inner_right ℝ fun w => inner_gradient_left.trans (a.grad x (sub hx) w)
  have mem : ma.toLp a.Y ∈ gradientSpace U := by
    have g := decaying_gradient_mem a.cu a.decay (ma.ae_eq e.symm)
    have eq : (ma.ae_eq e.symm).toLp _ = ma.toLp _ := Lp.ext
      ((ma.ae_eq e.symm).coeFn_toLp.trans (e.trans ma.coeFn_toLp.symm))
    rw [← eq]
    exact g
  have pr : ma.toLp _ = neumannProjection U (m.toLp Q) := by
    refine (neumannProjection_iff m _).mpr ⟨mem,?_⟩
    intro φ c k
    rw [← test φ c k]
    apply integral_congr_ae
    filter_upwards [ma.coeFn_toLp] with x hx
    rw [hx]
  have orth : ⟪m.toLp Q - ma.toLp a.Y, ma.toLp a.Y⟫ = 0 := by
    have z := (gradientSpace U).sub_starProjection_mem_orthogonal (m.toLp Q)
    rw [show (gradientSpace U).starProjection (m.toLp Q) = ma.toLp _ from pr.symm] at z
    exact (Submodule.mem_orthogonal' (gradientSpace U) _).mp z _ mem
  rw [cost_eq m,cost_eq ma,cost_eq (m.sub ma),MemLp.toLp_sub,norm_sub_sq_real]
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at orth
  rw [sub_eq_zero.mp orth]
  ring
  · exact m
  · exact ma


variable {i o : CurvedFace} {h k : AnglePoint → ℝ}

/-- The finite-energy field variations satisfy the differentiated weak flux
conditions against all compactly supported scalar tests. -/
structure Variations (i o : CurvedFace) (h k : AnglePoint → ℝ)
    (X Y Z : Space → Space) : Prop where
  mx : MemLp X 2 (volume.restrict (core i.R i.z))
  my : MemLp Y 2 (volume.restrict (core o.R o.z \ core i.R i.z))
  mz : MemLp Z 2 (volume.restrict (core o.R o.z)ᶜ)
  tx : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in core i.R i.z, ⟪X x,gradient φ x⟫) = shapeWork i i.X h (gradient φ)
  ty : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in core o.R o.z \ core i.R i.z, ⟪Y x,gradient φ x⟫) =
      shapeWork o o.X k (gradient φ) - shapeWork i i.Y h (gradient φ)
  tz : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in (core o.R o.z)ᶜ, ⟪Z x,gradient φ x⟫) = -shapeWork o o.Y k (gradient φ)

def stackCost (i o : CurvedFace) (X Y Z : Space → Space) :=
  cost (core i.R i.z) X + cost (core o.R o.z \ core i.R i.z) Y + cost (core o.R o.z)ᶜ Z

theorem stackCost_nonneg (i o : CurvedFace) (X Y Z : Space → Space) :
    0 ≤ stackCost i o X Y Z :=
  add_nonneg (add_nonneg (cost_nonneg _ _) (cost_nonneg _ _)) (cost_nonneg _ _)

/-- The magnetic and surface terms in the ideal quadratic form are the negative
pressure pairing plus exactly the energy of the orthogonal residual. -/
theorem Variations.split {X Y Z : Space → Space} (v : Variations i o h k X Y Z)
    (a : ShapeDerivative i o h k)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    stackCost i o X Y Z + normalWork i h h + normalWork o k k =
      -a.pairing h k + stackCost i o (X-a.innerSide.Y) (Y-a.shell.Y) (Z-a.outside.Y) := by
  have x := project_cost (ShapeDerivative.core_measurable i) subset_closure a.innerSide
    (a.inner_finite ci) v.mx (fun φ c f =>
      (a.inner_test oi axis ci (c.of_le (by norm_num))).trans (v.tx φ c f).symm)
  have y := project_cost (ShapeDerivative.shell_measurable i o) (ShapeDerivative.shell_subset i o)
    a.shell (a.shell_finite co) v.my (fun φ c f =>
      (a.shell_test oi oo axis ci co nest (c.of_le (by norm_num))).trans (v.ty φ c f).symm)
  have z := project_cost (ShapeDerivative.core_measurable o).compl Subset.rfl a.outside
    a.finite v.mz (fun φ c f =>
      (a.outside_test oo (nest (subset_closure axis)) co (c.of_le (by norm_num)) f).trans
      (v.tz φ c f).symm)
  rw [a.pairing_energy a oi oo axis ci co nest,stackCost,x,y,z]
  change _ = -(-stackCost i o a.innerSide.Y a.shell.Y a.outside.Y - _ - _) + _
  unfold stackCost
  ring

end Persist.LocalEnergy
end PlasmaLean.Circular.Construction.Flow
