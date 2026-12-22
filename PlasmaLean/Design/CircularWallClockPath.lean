/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWeightedAccumulation

/-! # Angular paths on a face with a positive analytic clock -/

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

def sectionPath (x t : ℝ) : Plane :=
  (i.R (x+t*i.ω) t-1,i.z (x+t*i.ω) t)

theorem section_point (x t : ℝ) :
    point (t,i.sectionPath x t) = i.toTestFace.map (x+t*i.ω,t) :=
  point_slice i.R i.z (x+t*i.ω,t)

theorem section_speed (pos : ∀ a u, 0 < i.R a u) (x t : ℝ) :
    0 < angular t (i.Y (point (t,i.sectionPath x t))) ∧
    HasDerivAt (i.sectionPath x) (speedOf i.Y t (i.sectionPath x t)) t := by
  let l := fun s => (x+s*i.ω,s)
  have dl : HasDerivAt l (i.ω,1) t := by
    simpa [l] using ((((hasDerivAt_id' t).mul_const i.ω).const_add x).prodMk (hasDerivAt_id' t))
  have pw := i.pos.trans_le (i.le (l t))
  have dy : DifferentiableAt ℝ (i.sectionPath x) t :=
    (slice_analytic i.ak (l t) trivial).differentiableAt.comp (f := l) t dl.differentiableAt
  have rad : 0 < 1+(i.sectionPath x t).1 := by
    simp only [sectionPath,add_sub_cancel]
    exact pos _ _
  have line : HasDerivAt (fun u => point (u,i.sectionPath x u))
      ((i.speed (l t))⁻¹ • i.Y (point (t,i.sectionPath x t))) t := by
    simp_rw [i.section_point]
    rw [← i.vel,map_smul,inv_smul_smul₀ pw.ne']
    exact (i.ak (l t) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt t dl
  exact cylindrical pw rad dy line

end ClockFace
end Persist

end PlasmaLean.Circular.Construction.Flow
