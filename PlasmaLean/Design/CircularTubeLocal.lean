/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubePatch

/-! # Analyticity gives simultaneous local derivative estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {q : Angles → ℂ} {y : Angles} {B : ℝ}

theorem local_patch (ap : AnalyticAt ℂ P y) (aq : AnalyticAt ℂ q y) (nz : q y ≠ 0)
    (law : ∀ᶠ z in 𝓝 y, (fderiv ℂ P z).det * q z = q (P z)) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 y, Patch P q z B := by
  have bnd {V : Type} [NormedAddCommGroup V] {f : Angles → V} (c : ContinuousAt f y) :
      ∃ b : ℝ, ∀ᶠ z in 𝓝 y, ‖f z‖ ≤ b :=
    ⟨‖f y‖+1, (c.norm.eventually (gt_mem_nhds (by linarith : ‖f y‖ < ‖f y‖+1))).mono
      fun _ h => le_of_lt h⟩
  obtain ⟨a,ha⟩ := bnd ap.fderiv.continuousAt
  obtain ⟨b,hb⟩ := bnd ap.fderiv.fderiv.continuousAt
  obtain ⟨c,hc⟩ := bnd aq.continuousAt
  obtain ⟨d,hd⟩ := bnd (aq.continuousAt.inv₀ nz)
  obtain ⟨e,he⟩ := bnd aq.fderiv.continuousAt
  refine ⟨max (max a b) (max c (max d e)),?_⟩
  filter_upwards [ap.eventually_analyticAt,aq.eventually_analyticAt,aq.continuousAt.eventually_ne nz,
    ha,hb,hc,hd,he,law] with z p q' n A B C D E l
  change ‖(q z)⁻¹‖ ≤ d at D
  exact ⟨p.differentiableAt,p.fderiv.differentiableAt,q'.differentiableAt,n,
    by grind,by grind,by grind,by grind,by grind,l⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
