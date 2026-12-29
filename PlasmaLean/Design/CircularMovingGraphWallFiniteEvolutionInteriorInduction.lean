/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDensity

/-! # Cauchy formula for the magnetic flux from the induction equation -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

variable {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

private theorem inverse_stationary {A : ℝ → Space →L[ℝ] Space} {b : ℝ → Space}
    {L : Space →L[ℝ] Space} (p : ∀ᶠ s in 𝓝 t, (A s).IsInvertible)
    (a : HasDerivAt A (L.comp (A t)) t) (z : HasDerivAt b (L (b t)) t) :
    HasDerivAt (fun s => (A s).inverse (b s)) 0 t := by
  let y := fun s => (A s).inverse (b s)
  have q : DifferentiableAt ℝ y t :=
    (((p.self_of_nhds.contDiffAt_map_inverse (n:=1)).differentiableAt
      one_ne_zero).comp _ a.differentiableAt).clm_apply z.differentiableAt
  have e : (fun s => A s (y s)) =ᶠ[𝓝 t] b := by
    filter_upwards [p] with s hs
    exact congrArg (fun M : Space →L[ℝ] Space => M (b s)) hs.self_comp_inverse
  have k := (a.clm_apply q.hasDerivAt).unique (z.congr_of_eventuallyEq e)
  rw [ContinuousLinearMap.comp_apply,show A t (y t) = b t from e.self_of_nhds] at k
  have m : deriv y t = 0 := p.self_of_nhds.injective
    ((add_left_cancel (k.trans (add_zero _).symm)).trans (map_zero _).symm)
  exact m ▸ q.hasDerivAt

namespace System

variable (s : System Ω I B μ p ρ γ N U G) (h : Patch Ω K P I) (f : Follows Ω I P U)
    (ht : t ∈ I) (hx : x ∈ Ω)
include s h f ht hx

/-- The advected field multiplied by the Jacobian solves the same
linear deformation equation as every column of the material gradient. -/
theorem flux_rate :
    HasDerivAt (fun r => J P r x • G r (P r x))
      (fderiv ℝ (U t) (P t x) (J P t x • G t (P t x))) t := by
  have d := f.path_rate h ht hx (s.dg t ht _ (h.mem ht hx))
  rw [s.induction t ht _ (h.mem ht hx)] at d
  have e := (f.jac_rate h ht hx).smul d
  rw [smul_sub,← mul_smul,sub_add_cancel] at e
  rw [map_smul]
  exact e

theorem flux_constant :
    HasDerivAt (fun r => (F P r x).inverse (J P r x • G r (P r x))) 0 t := by
  have a := rate_F h.regular t x
  rw [s.gradient_rate h f ht hx] at a
  refine inverse_stationary ?_ a (s.flux_rate h f ht hx)
  filter_upwards [(rate_J h.regular t x).continuousAt.eventually
    (lt_mem_nhds (h.positive ht x))] with r hr using invertible hr

/-- The magnetic field in the classical equations is exactly the
frozen-in pushforward used by the wall energy and momentum laws. -/
theorem magnetic_eq (k : Convex ℝ I) (h0 : 0 ∈ I) : G t x = pushField (P t) B x := by
  let y := (P t).symm x
  have m : y ∈ Ω := h.mem_symm ht hx
  have z := equal_of_stationary
    (z:=fun r => (F P r y).inverse (J P r y • G r (P r y))) k ht h0
    (fun r hr => s.flux_constant h f hr m)
  have q : J P 0 y = 1 := by simp [J,F,h.start,Homeomorph.refl,ContinuousLinearMap.det]
  have a : F P 0 y = ContinuousLinearMap.id ℝ _ := by
    rw [F,h.start,Homeomorph.refl_apply,fderiv_id]
  rw [q,a,h.start,Homeomorph.refl_apply,id_eq,(s.initial _ m).2,one_smul,
    ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    show P t y = x from (P t).apply_symm_apply _] at z
  have b := congrArg (F P t y) z
  change ((F P t y).comp (F P t y).inverse) _ = _ at b
  rw [(invertible (h.positive ht y)).self_comp_inverse,ContinuousLinearMap.id_apply] at b
  change G t x = |J P t y|⁻¹ • F P t y (B y)
  rw [abs_of_pos (h.positive ht y),← b,inv_smul_smul₀ (h.positive ht y).ne']

end System

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
