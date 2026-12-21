/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReducedDrift

/-! # Positive Jacobian of the phase and energy coordinates -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ}

namespace PhaseData
variable (D : PhaseData g θ)

theorem phase_jacobian (u : ℝ) :
    let x : ℝ × ℝ × Plane := (u,2-cos θ,0)
    0 < fderiv ℝ D.velocity x (0,1,0) * fderiv ℝ D.angle x (1,0,0) -
      fderiv ℝ D.velocity x (1,0,0) * fderiv ℝ D.angle x (0,1,0) := by
  let a := 2-cos θ
  let z : ℝ × Plane := (a,0)
  let x := (u,z)
  let t := D.angle x
  let v := D.velocity x
  let F := fun s => g.energyGap (s,z)
  let w := g.flightWeight z
  let C := phaseClock (D.l z) (D.r z) (fun s => D.G (s,z)) w u
  obtain ⟨_,ll,rr,_,eq,dg,pg,_,pw,_⟩ := D.near.self_of_nhds
  have mem : t ∈ Icc (D.l z) (D.r z) := phase_mem (ll.trans rr) u
  have wt : 0 < w t := pw _ mem
  have orb := phase_orbit (f := F) (ll.trans rr) eq dg pg pw u
  have cp : 0 < C := orb.1
  have da := ((D.angle_smooth u 1).differentiableAt (by simp)).hasFDerivAt
  have dv := ((D.velocity_smooth u 1).differentiableAt (by simp)).hasFDerivAt
  have du := (hasDerivAt_id' u).prodMk (hasDerivAt_const u z)
  have ea : fderiv ℝ D.angle x (1,0,0) = C*(v/w t) :=
    by
      have h := da.comp_hasDerivAt u du
      apply h.unique
      exact orb.2.2.1
  have ev : fderiv ℝ D.velocity x (1,0,0) = C*(deriv F t / w t) :=
    by
      have h := dv.comp_hasDerivAt u du
      apply h.unique
      exact orb.2.2.2
  have df : DifferentiableAt ℝ F t := by
    rw [show F = fun s => (s-D.l z)*(D.r z-s)*D.G (s,z) from funext eq]
    exact ((((hasDerivAt_id' t).sub_const (D.l z)).mul
      ((hasDerivAt_id' t).const_sub (D.r z))).mul (dg t mem).hasDerivAt).differentiableAt
  let b := fun e : ℝ => (u,e,(0:Plane))
  have db : HasDerivAt b (0,1,0) a :=
    (hasDerivAt_const a u).prodMk ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (0:Plane)))
  have lhs := (((dv.comp_hasDerivAt a db).pow 2).div_const 2).sub
    ((hasDerivAt_id' a).sub_const a)
  have rhs := df.hasDerivAt.comp a (da.comp_hasDerivAt a db)
  have hb : ((2:ℕ):ℝ)*v^(2-1:ℕ)*fderiv ℝ D.velocity x (0,1,0)/2-1 =
      deriv F t * fderiv ℝ D.angle x (0,1,0) := by
    apply lhs.unique
    apply rhs.congr_of_eventuallyEq
    have tend : Tendsto (fun e : ℝ => (e,(0:Plane))) (𝓝 a) (𝓝 z) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [tend.eventually D.near] with e he
    obtain ⟨_,lo,hi,_,eF,dG,pG,_,pW,_⟩ := he
    have energy : D.velocity (b e)^2/2 = g.energyGap (D.angle (b e),e,0) :=
      (phase_orbit (f := fun s => g.energyGap (s,e,0)) (lo.trans hi) eF dG pG pW u).2.1
    change D.velocity (b e)^2/2 - (e-a) = F (D.angle (b e))
    rw [energy]
    simp only [F,z,energyGap]
    ring
  norm_num at hb
  change 0 < fderiv ℝ D.velocity x (0,1,0) * fderiv ℝ D.angle x (1,0,0) -
    fderiv ℝ D.velocity x (1,0,0) * fderiv ℝ D.angle x (0,1,0)
  rw [ea,ev]
  convert div_pos cp wt using 1
  field_simp
  nlinarith

end PhaseData
end PlasmaLean.Circular.Construction.Flow
