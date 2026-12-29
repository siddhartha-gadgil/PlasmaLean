/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleVacuum
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTheorem

/-! # Spatial regularity and scaling of all actual Eulerian derivatives -/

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

namespace Scale


open Hyperbolic Interior

variable {L : ℝ} (pl : 0 < L) {D E : Set Space} {I I' : Set ℝ}
    {R : ℝ → Space ≃ₜ Space} {t ε : ℝ} {B F : Space → Space}

theorem back_point (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    Dilation.back L (path pl R t x) = R (L⁻¹*t) (Dilation.back L x) :=
  back_apply pl _ _

theorem physical (R : ℝ → Space ≃ₜ Space) (B : Space → Space) (t : ℝ) :
    MHD.physical (B ∘ Dilation.back L) (path pl R) t =
      MHD.physical B R (L⁻¹*t) ∘ Dilation.back L := by
  funext x
  rw [MHD.physical,push_path,density_path,spatial_velocity]
  rfl

theorem jet_back (L : ℝ) (f : Profile MHD.Index) (i : MHD.Index) (w : Limit.Word)
    (x : Space) :
    Limit.jet (f ∘ Dilation.back L) i w x =
      (L⁻¹)^w.length * Limit.jet f i w (Dilation.back L x) := by
  induction w generalizing x with
  | nil =>
    change f (Dilation.back L x) i = (L⁻¹)^0 * f (Dilation.back L x) i
    simp
  | cons a w ih =>
    have j : Limit.jet (f ∘ Dilation.back L) i w =
        (L⁻¹)^w.length • fun y : Space => Limit.jet f i w (L⁻¹ • y) := funext ih
    change fderiv ℝ (Limit.jet (f ∘ Dilation.back L) i w) x (coordVec a) =
      _ * fderiv ℝ (Limit.jet f i w) (Dilation.back L x) (coordVec a)
    rw [j,fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,
      List.length_cons,pow_succ,mul_assoc]
    rfl

/-- Coordinate derivatives are taken in physical space before
evaluation at corresponding particle positions. -/
theorem jet_difference (R : ℝ → Space ≃ₜ Space) (B : Space → Space)
    (t : ℝ) (x : Space) (i : MHD.Index) (w : Limit.Word) :
    |Limit.jet (MHD.physical (B ∘ Dilation.back L) (path pl R) t) i w (path pl R t x) -
      Limit.jet (MHD.quiet (B ∘ Dilation.back L) t) i w x| =
    (L⁻¹)^w.length * |Limit.jet (MHD.physical B R (L⁻¹*t)) i w (R (L⁻¹*t) (Dilation.back L x)) -
      Limit.jet (MHD.quiet B (L⁻¹*t)) i w (Dilation.back L x)| := by
  rw [physical,show MHD.quiet (B ∘ Dilation.back L) t =
      MHD.quiet B (L⁻¹*t) ∘ Dilation.back L from rfl,
    jet_back,jet_back,back_point,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (L⁻¹)^w.length)]

include pl in
theorem closure_pull (D : Set Space) :
    closure (Dilation.back L ⁻¹' D) = Dilation.back L ⁻¹' closure D := by
  let a := (Homeomorph.smulOfNeZero L pl.ne' : Space ≃ₜ Space)
  have e (S : Set Space) : Dilation.back L ⁻¹' S = a '' S := by
    rw [a.image_eq_preimage_symm]
    rfl
  rw [e,e,a.image_closure]

theorem open_regular (q : MapsTo (fun t => L⁻¹*t) I' I) (r : Drift.OpenRegular D E F B R I) :
    Drift.OpenRegular (Dilation.back L ⁻¹' D) (Dilation.back L ⁻¹' E)
      (F ∘ Dilation.back L) (B ∘ Dilation.back L) (path pl R) I' := by
  have g : ContDiff ℝ 4 (Dilation.back L) := by unfold Dilation.back; fun_prop
  constructor
  · intro t ht x hx
    rw [path_image] at hx
    rw [physical]
    exact (r.core _ (q ht) _ hx).comp x g.contDiffAt
  intro t ht x hx
  rw [closure_pull pl,← preimage_sdiff,path_image] at hx
  rw [physical]
  exact (r.shell _ (q ht) _ hx).comp x g.contDiffAt

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
