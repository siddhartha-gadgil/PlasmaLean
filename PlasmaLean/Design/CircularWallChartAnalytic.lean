/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInverseBand
public import PlasmaLean.Design.CircularWallDensityChart
public import PlasmaLean.Design.CircularWallAnalyticPrimitive

/-! # Uniform analytic band for the action coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries



open Persist Filter Topology


theorem analytic_flat_band {C : Plane → Plane} (deg : degree C)
    (a : ∀ t : ℝ, AnalyticAt ℝ C (t,0)) :
    ∃ s : ℝ, 0 < s ∧ AnalyticOnNhd ℝ C (flatBand s) := by
  let S := {x : Plane | AnalyticAt ℝ C x}
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr fun x (hx : AnalyticAt ℝ C x) =>
    hx.eventually_analyticAt
  let p : Plane := (2*π,0)
  have per : Function.Periodic (fun y => y ∈ S) p := by
    intro y
    apply propext
    change AnalyticAt ℝ C (y+p) ↔ AnalyticAt ℝ C y
    constructor
    · intro h
      have b : AnalyticAt ℝ (fun x : Plane => x+p) y := analyticAt_id.add analyticAt_const
      have eq : (fun x => C (x+p) - p) = C := by funext x; rw [deg,add_sub_cancel_right]
      rw [← eq]
      exact (h.comp_of_eq b rfl).sub analyticAt_const
    · intro h
      have b : AnalyticAt ℝ (fun x : Plane => x-p) (y+p) := analyticAt_id.sub analyticAt_const
      have eq : (fun x => C (x-p) + p) = C := by funext x; rw [← deg,sub_add_cancel]
      rw [← eq]
      exact (h.comp_of_eq b (by simp)).add analyticAt_const
  obtain ⟨s,ps,sub⟩ := flat_cover op a per
  exact ⟨s,ps,fun _ hx => sub hx⟩

theorem densityChart_analytic {ρ : Plane → ℝ} {r : ℝ} (pr : 0 < r)
    (a : AnalyticOnNhd ℝ ρ (flatBand r)) (per : Function.Periodic ρ ((2*π,0) : Plane)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ AnalyticOnNhd ℝ (densityChart ρ) (flatBand s) := by
  have an (t : ℝ) : AnalyticAt ℝ (densityChart ρ) (t,0) :=
    analyticAt_fst.prod (primitive_analytic (a (t,0) (by simpa [flatBand,band] using pr)))
  obtain ⟨s,ps,ac⟩ := analytic_flat_band (densityChart_degree per) an
  exact ⟨min s r,lt_min ps pr,min_le_right _ _,ac.mono
    (fun x hx => lt_of_lt_of_le (show |x.2-0| < min s r from hx) (min_le_left s r))⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
