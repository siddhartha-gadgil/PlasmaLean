/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTwisting

/-! # Magnetic section weights for vacuum fields in a collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def fluxWeight (B : Space → Space) (x : Plane) := angular 0 (B (point (0,x)))

variable {B : Space → Space} {V : Set Space} {x : Plane}

theorem flux_analytic (vac : VacuumField V B) (m : point (0,x) ∈ V) :
    AnalyticAt ℝ (fluxWeight B) x := by
  let C := fun y : Plane => point (0,y)
  have c : ContDiffAt ℝ ⊤ C x := by unfold C point position circle; fun_prop
  have f : ContDiffAt ℝ ⊤ (B ∘ C) x := (vac.analyticOnNhd _ m).contDiffAt.comp x c
  have e : fluxWeight B = fun y => (B ∘ C) y 1 := by
    funext y
    simp [fluxWeight,angular,C]
  rw [e]
  exact ((contDiffAt_piLp 2).mp f 1).analyticAt

theorem ends (tr : Travels V B (2*π) x) :
    (point (0,x) ∈ V ∧ 0 < fluxWeight B x) ∧
    (point (0,back B (2*π) x) ∈ V ∧ 0 < fluxWeight B (back B (2*π) x)) := by
  obtain ⟨y,y0,yT,h⟩ := tr
  have a := (h 0 ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩).2
  have b := (h _ (right_mem_Icc.mpr (neg_le_self two_pi_pos.le))).2
  rw [y0] at a
  refine ⟨a,?_⟩
  rw [yT]
  simpa [fluxWeight,point,position,circle,angular] using b

end Persist

end PlasmaLean.Circular.Construction.Flow
