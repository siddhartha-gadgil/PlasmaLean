/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHomotopy

/-! # Joint regularity for the straight homotopy potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem potential_joint {Y D : Space → Space} {Ω : Set Space} (vac : VacuumField Ω Y)
    {t : ℝ} {x : Space} (cd : ContDiffAt ℝ 1 D x) (mem : slide D t x ∈ Ω) :
    ContDiffAt ℝ 1 (Function.uncurry (potential Y D)) (t,x) := by
  have d := cd.comp (t,x) contDiffAt_snd
  have a : ContDiffAt ℝ 1 (Function.uncurry (slide D)) (t,x) :=
    contDiffAt_snd.add (contDiffAt_fst.smul d)
  exact ((vac.analyticOnNhd _ mem).contDiffAt.comp (t,x) a).inner ℝ d

theorem potential_reg {Y D : Space → Space} {Ω : Set Space} (vac : VacuumField Ω Y)
    {t : ℝ} {x : Space} (cd : ContDiffAt ℝ 1 D x) (mem : slide D t x ∈ Ω) :
    ContDiffAt ℝ 1 (potential Y D t) x :=
  (potential_joint vac cd mem).comp (f := fun y => (t,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem potential_cont {Y D : Space → Space} {Ω : Set Space} (vac : VacuumField Ω Y)
    {K : Set Space} (cd : ∀ x ∈ K, ContDiffAt ℝ 1 D x)
    (mem : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, slide D t x ∈ Ω)
    {W : Space → Space} (cw : ContinuousOn W K) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (potential Y D z.1) z.2 (W z.2))
      (Icc (0:ℝ) 1 ×ˢ K) := by
  have c : ContinuousOn (fderiv ℝ (Function.uncurry (potential Y D))) (Icc (0:ℝ) 1 ×ˢ K) :=
    fun z hz => ((potential_joint vac (cd _ hz.2) (mem _ hz.1 _ hz.2)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  have w : ContinuousOn (fun z : ℝ × Space => ((0:ℝ),W z.2)) (Icc (0:ℝ) 1 ×ˢ K) :=
    continuousOn_const.prodMk (cw.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  refine (c.clm_apply w).congr ?_
  intro z hz
  have p := (potential_joint vac (cd _ hz.2) (mem _ hz.1 _ hz.2)).differentiableAt one_ne_zero
  have e := p.hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact congrArg (fun L : Space →L[ℝ] ℝ => L (W z.2)) e.fderiv

end PlasmaLean.Circular.Construction.Flow.Persist
