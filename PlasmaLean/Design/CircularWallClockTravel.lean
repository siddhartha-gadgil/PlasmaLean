/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockPath
public import PlasmaLean.Design.CircularWallLocalReturn

/-! # Exact section returns on a clock face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist




namespace ClockFace
variable (i : ClockFace)


theorem section_travel {V : Set Space} (pos : ∀ a u, 0 < i.R a u)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V) (x : ℝ) :
    Travels V i.Y (2*π) (i.sectionPath x 0) ∧
    back i.Y (2*π) (i.sectionPath x 0) = i.sectionPath (x+2*π*i.ω) 0 := by
  have mem (t : ℝ) : point (t,i.sectionPath x t) ∈ V := by
    rw [i.section_point]
    exact sub (mem_range_self _)
  have path : Path i.Y (2*π) (i.sectionPath x 0) (i.sectionPath x) := by
    refine ⟨rfl,?_⟩
    intro t _
    obtain ⟨p,d⟩ := i.section_speed pos x t
    exact ⟨d,(speed_analytic vac (mem t) p).contDiffAt⟩
  have eq := path.back_eq two_pi_pos.le
  refine ⟨⟨_,rfl,eq,fun t _ => ⟨(i.section_speed pos x t).2,mem t,
    (i.section_speed pos x t).1⟩⟩,eq.trans ?_⟩
  have r := i.emb.per_φ_R (x+2*π*i.ω) 0
  have z := i.emb.per_φ_z (x+2*π*i.ω) 0
  rw [zero_add] at r z
  simp [sectionPath,r,z]

end ClockFace
end Persist

end PlasmaLean.Circular.Construction.Flow
