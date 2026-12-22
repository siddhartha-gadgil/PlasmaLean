/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrozen

/-! # Pullback along a straight homotopy from a reference collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

def collapse (A D : ℝ × Plane → Space) (t : ℝ) (x : ℝ × Plane) := A x + t • D x

def collapsePotential (Y : Space → Space) (A D : ℝ × Plane → Space) (t : ℝ) (x : ℝ × Plane) :=
  inner ℝ (Y (collapse A D t x)) (D x)

theorem collapse_deriv {Ω : Set Space} {Y : Space → Space} {A D : ℝ × Plane → Space}
    {x : ℝ × Plane} {t : ℝ} (vac : VacuumField Ω Y)
    (da : DifferentiableAt ℝ A x) (dd : DifferentiableAt ℝ D x)
    (mem : collapse A D t x ∈ Ω) (v : ℝ × Plane) :
    HasDerivAt (fun s => inner ℝ (Y (collapse A D s x)) (fderiv ℝ A x v + s • fderiv ℝ D x v))
      (fderiv ℝ (collapsePotential Y A D t) x v) t := by
  have dy := (vac.analyticOnNhd _ mem).differentiableAt
  have sx : HasFDerivAt (collapse A D t)
      (fderiv ℝ A x + t • fderiv ℝ D x) x :=
    da.hasFDerivAt.add (dd.hasFDerivAt.const_smul t)
  have d : HasDerivAt (fun s : ℝ => collapse A D s x) (D x) t := by
    simpa [collapse] using ((hasDerivAt_id' t).smul_const (D x)).const_add (A x)
  have dv : HasDerivAt (fun s : ℝ => fderiv ℝ A x v + s • fderiv ℝ D x v)
      (fderiv ℝ D x v) t := by
    simpa using ((hasDerivAt_id' t).smul_const (fderiv ℝ D x v)).const_add (fderiv ℝ A x v)
  have exp : fderiv ℝ (collapsePotential Y A D t) x v =
      ⟪Y (collapse A D t x),fderiv ℝ D x v⟫ +
        ⟪fderiv ℝ Y (collapse A D t x) (D x),fderiv ℝ A x v + t • fderiv ℝ D x v⟫ := by
    have e := fderiv_inner_apply ℝ (dy.comp x sx.differentiableAt) dd v
    rw [fderiv_comp x dy sx.differentiableAt,sx.fderiv] at e
    rw [inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero _ mem) (D x)]
    exact e
  rw [exp]
  exact (dy.hasFDerivAt.comp_hasDerivAt t d).inner ℝ dv

theorem collapse_joint {Y : Space → Space} {A D : ℝ × Plane → Space} {Ω : Set Space} (vac : VacuumField Ω Y)
    {t : ℝ} {x : ℝ × Plane} (ca : ContDiffAt ℝ 1 A x) (cd : ContDiffAt ℝ 1 D x) (mem : collapse A D t x ∈ Ω) :
    ContDiffAt ℝ 1 (Function.uncurry (collapsePotential Y A D)) (t,x) := by
  have d := cd.comp (t,x) contDiffAt_snd
  have a : ContDiffAt ℝ 1 (Function.uncurry (collapse A D)) (t,x) :=
    (ca.comp (t,x) contDiffAt_snd).add (contDiffAt_fst.smul d)
  exact ((vac.analyticOnNhd _ mem).contDiffAt.comp (t,x) a).inner ℝ d

theorem collapse_reg {Y : Space → Space} {A D : ℝ × Plane → Space} {Ω : Set Space} (vac : VacuumField Ω Y)
    {t : ℝ} {x : ℝ × Plane} (ca : ContDiffAt ℝ 1 A x) (cd : ContDiffAt ℝ 1 D x) (mem : collapse A D t x ∈ Ω) :
    ContDiffAt ℝ 1 (collapsePotential Y A D t) x :=
  (collapse_joint vac ca cd mem).comp (f := fun y => (t,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem collapse_cont {Y : Space → Space} {A D : ℝ × Plane → Space} {Ω : Set Space} (vac : VacuumField Ω Y)
    {K : Set (ℝ × Plane)} (ca : ∀ x ∈ K, ContDiffAt ℝ 1 A x) (cd : ∀ x ∈ K, ContDiffAt ℝ 1 D x)
    (mem : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, collapse A D t x ∈ Ω)
    {W : ℝ × Plane → ℝ × Plane} (cw : ContinuousOn W K) :
    ContinuousOn (fun z : ℝ × ℝ × Plane => fderiv ℝ (collapsePotential Y A D z.1) z.2 (W z.2))
      (Icc (0:ℝ) 1 ×ˢ K) := by
  have c : ContinuousOn (fderiv ℝ (Function.uncurry (collapsePotential Y A D))) (Icc (0:ℝ) 1 ×ˢ K) :=
    fun z hz => ((collapse_joint vac (ca _ hz.2) (cd _ hz.2) (mem _ hz.1 _ hz.2)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  have w : ContinuousOn (fun z : ℝ × ℝ × Plane => ((0:ℝ),W z.2)) (Icc (0:ℝ) 1 ×ˢ K) :=
    continuousOn_const.prodMk (cw.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  refine (c.clm_apply w).congr ?_
  intro z hz
  have p := (collapse_joint vac (ca _ hz.2) (cd _ hz.2) (mem _ hz.1 _ hz.2)).differentiableAt one_ne_zero
  have e := p.hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact congrArg (fun L : ℝ × Plane →L[ℝ] ℝ => L (W z.2)) e.fderiv


end Persist

end PlasmaLean.Circular.Construction.Flow
