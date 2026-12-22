/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInvariant

/-! # Intersection for a canonical map fixing the zero graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



open Persist

theorem action_hit {F : Plane → Plane} {r s : ℝ} {Y : ℝ → Plane}
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r)) (df : degree F)
    (ar : Preserves (band (fun _ => 0) r) F (fun _ => 1))
    (inv : ∀ t, (F (t,0)).2 = 0) (le : s ≤ r)
    (safe : MapsTo F (band (fun _ => 0) s) (band (fun _ => 0) r))
    (cy : ContDiff ℝ 2 Y) (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (ins : ∀ t, |(Y t).2| < s) (py : ∀ t, 0 < deriv (fun u => (Y u).1) t)
    (pz : ∀ t, 0 < deriv (fun u => (F (Y u)).1) t) :
    ∃ t u, F (Y t) = Y u := by
  have a : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ := fun _ _ => analyticAt_const
  have p : Function.Periodic (fun _ : ℝ => (0:ℝ)) (2*π) := fun _ => rfl
  have m (t) : Y t ∈ band (fun _ => 0) s := by simpa [band] using ins t
  have mr (t) : Y t ∈ band (fun _ => 0) r := lt_of_lt_of_le (m t) le
  have c : ContDiff ℝ 1 Y := cy.of_le (by norm_num)
  have z : ContDiff ℝ 1 (F ∘ Y) :=
    contDiff_iff_contDiffAt.mpr fun t => (af _ (mr t)).contDiffAt.comp t c.contDiffAt
  have dz (t) : (F ∘ Y) (t+2*π) = (F ∘ Y) t + ((2*π,0):Plane) := by
    simp only [Function.comp_apply,dy,df (Y t)]
  exact meet_of_action a p (fun _ _ => analyticAt_const) (fun _ _ => one_pos) ar.1 c z
    dy dz mr (fun t => safe (m t)) py pz (action_preserved a p af df ar inv le safe cy dy m)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
