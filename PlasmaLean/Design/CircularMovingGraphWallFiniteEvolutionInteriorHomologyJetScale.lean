/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetOpen

/-! # The exact scale factor in each Eulerian derivative -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {t k T τ L ε : ℝ} {B F : Space → Space} {x : Space} {φ : Space → ℝ}
    {Z : ℝ → Profile MHD.Index}

theorem scaled_jet (b : ℝ) (f : Profile MHD.Index) (i : MHD.Index) (w : Limit.Word)
    (x : Space) :
    Limit.jet (fun y => f (b • y)) i w x =
      b^w.length * Limit.jet f i w (b • x) := by
  induction w generalizing x with
  | nil =>
    change f (b • x) i = b^0 * f (b • x) i
    simp
  | cons a w ih =>
    have j : Limit.jet (fun y => f (b • y)) i w =
        b^w.length • fun y : Space => Limit.jet f i w (b • y) := funext ih
    change fderiv ℝ (Limit.jet (fun y => f (b • y)) i w) x (coordVec a) =
      _ * fderiv ℝ (Limit.jet f i w) (b • x) (coordVec a)
    rw [j,fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,
      List.length_cons,pow_succ,mul_assoc]
    rfl

theorem Run.affine_jet (h : Run φ k I B P Z) (d : Continuous φ) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : 25/32 < φ x)
    (F : Space → Space) (i : MHD.Index) (w : Limit.Word) :
    Limit.jet (MHD.physical F P t) i w (P t x) =
      (a k t)⁻¹ ^ w.length * Limit.jet (affine k F t) i w x := by
  have s := h.slice _ ht
  rw [(s.high _ hx).1,← MHD.jet_equal (h.affine_germ d ht u hx F) i w,scaled_jet,
    ← mul_assoc,← mul_pow,inv_mul_cancel₀ s.scale.ne',one_pow,one_mul]

/-- The velocity and density coordinates are independent of the
magnetic field. Their spatial derivatives for the affine motion can
be read from this fixed profile. -/
def basic : Profile MHD.Index := fun y => MHD.pack 2 y 0

def factor (k t : ℝ) (i : MHD.Index) (w : Limit.Word) : ℝ :=
  match i with
  | .inl _ => (a k t)⁻¹ ^ w.length * ((a k t)⁻¹ ^ 3 - 1)
  | .inr (.inl _) => (a k t)⁻¹ ^ w.length * k
  | .inr (.inr _) => (a k t)⁻¹ ^ (w.length + 2) - 1

def reference (F : Space → Space) (i : MHD.Index) : Profile MHD.Index :=
  match i with
  | .inr (.inr _) => MHD.quiet F 0
  | _ => basic

/-- Identification of the actual Eulerian difference for every order,
including the power a^(-n-2) for magnetic derivatives of order n. -/
theorem Run.affine_difference (h : Run φ k I B P Z) (d : Continuous φ) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : 25/32 < φ x)
    (F : Space → Space) (i : MHD.Index) (w : Limit.Word) :
    Limit.jet (MHD.physical F P t) i w (P t x) - Limit.jet (MHD.quiet F t) i w x =
      factor k t i w * Limit.jet (reference F i) i w x := by
  rw [h.affine_jet d ht u hx]
  rcases i with i | i | i
  · have j : (fun y => affine k F t y MHD.den) =
        ((a k t)⁻¹ ^ 3 - 1) • fun y => basic y MHD.den := by
      funext y
      change _ = ((a k t)⁻¹ ^ 3 - 1) * ((2:ℝ)-1)
      rw [show (2:ℝ)-1 = 1 by norm_num,mul_one]
      rfl
    change _ * Hyperbolic.D w (fun y => affine k F t y MHD.den) x -
      Hyperbolic.D w (fun _ => (1:ℝ)-1) x =
        (_ * _) * Hyperbolic.D w (fun y => basic y MHD.den) x
    rw [j,Drift.scale_D,sub_self,MHD.zero_derivative,Pi.smul_apply,smul_eq_mul,
      sub_zero,mul_assoc]
  · have j : (fun y => affine k F t y (MHD.vel i)) =
        k • fun y => basic y (MHD.vel i) := rfl
    change _ * Hyperbolic.D w (fun y => affine k F t y (MHD.vel i)) x -
      Hyperbolic.D w (fun _ => 0) x =
        (_ * _) * Hyperbolic.D w (fun y => basic y (MHD.vel i)) x
    rw [j,Drift.scale_D,MHD.zero_derivative,Pi.smul_apply,smul_eq_mul,sub_zero,mul_assoc]
  have j : (fun y => affine k F t y (MHD.mag i)) =
      (a k t)⁻¹ ^ 2 • fun y => MHD.quiet F t y (MHD.mag i) := rfl
  change _ * Hyperbolic.D w (fun y => affine k F t y (MHD.mag i)) x -
    Hyperbolic.D w (fun y => MHD.quiet F t y (MHD.mag i)) x =
      ((a k t)⁻¹ ^ (w.length + 2) - 1) * Hyperbolic.D w (fun y => MHD.quiet F t y (MHD.mag i)) x
  rw [j,Drift.scale_D,Pi.smul_apply,smul_eq_mul,pow_add,sub_mul,one_mul,mul_assoc]

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
