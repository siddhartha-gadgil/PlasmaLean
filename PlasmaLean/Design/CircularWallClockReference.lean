/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBarrierEndpoints

/-! # The reference torus as the suspension of its central section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


namespace ClockFace
variable (i : ClockFace) {V : Set Space}
    (pos : ∀ a u, 0 < i.R a u) (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
include pos vac sub

theorem clock_reference : SweptTorus V i.Y i.sectionCurve (2*π*i.ω) 0 := by
  have ip (x y) (h : i.sectionCurve x = i.sectionCurve y) : ∃ n : ℤ, x = y + n • (2*π) := by
    have e : i.sectionChart (y,0) = i.sectionChart (x,0) := by
      rw [i.sectionChart_zero,i.sectionChart_zero]
      exact h.symm
    obtain ⟨n,hn⟩ := i.section_center e
    exact ⟨n,congrArg Prod.fst hn⟩
  have ps (x) : 0 < 1+(i.sectionCurve x).1 := by
    simpa [sectionCurve,sectionPath] using pos x 0
  unfold SweptTorus
  rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
  exact clock_sweep_embedded vac i.sectionCurve_analytic
    (fun x => (i.section_travel pos vac sub x).1)
    (fun x => (i.section_travel pos vac sub x).2) i.sectionCurve_period ps i.irr ip 0

theorem clock_reference_eq (x t : ℝ) :
    sweptMap i.Y i.sectionCurve (2*π*i.ω) 0 (x,t) = i.toTestFace.map (-x,t) := by
  let w := turnAngle t
  let s := -x-w*i.ω
  have path : Path i.Y (2*π) (i.sectionCurve s) (i.sectionPath s) := by
    refine ⟨rfl,?_⟩
    intro t _
    obtain ⟨p,d⟩ := i.section_speed pos s t
    have m : point (t,i.sectionPath s t) ∈ V := by
      rw [i.section_point]
      exact sub (mem_range_self _)
    exact ⟨d,(speed_analytic vac m p).contDiffAt⟩
  have eq : track i.Y (i.sectionCurve s) w = slice i.R i.z (-x,w) := by
    rw [track_eq path (Ioo_subset_Icc_self (turn_open t))]
    simp [sectionPath,slice,s,w]
  have per : Function.Periodic (fun y => slice i.R i.z (-x,y)) (2*π) := by
    intro y
    simp [slice,i.emb.per_φ_R,i.emb.per_φ_z]
  have red : slice i.R i.z (-x,w) = slice i.R i.z (-x,t) :=
    per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 t)
  unfold sweptMap torusMap
  simp only [mul_div_cancel_left₀ _ two_pi_pos.ne',Int.cast_zero,zero_mul,zero_sub,suspend]
  rw [eq.trans red,cyl_position]
  exact point_slice i.R i.z (-x,t)

theorem clock_reference_range :
    range (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) = range i.toTestFace.map := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    exact ⟨_,(i.clock_reference_eq pos vac sub x t).symm⟩
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    exact ⟨(-x,t),by simpa using i.clock_reference_eq pos vac sub (-x) t⟩

end ClockFace
end PlasmaLean.Circular.Construction.Flow.Persist
