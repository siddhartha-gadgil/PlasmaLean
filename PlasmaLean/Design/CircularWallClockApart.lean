/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockSweep
public import PlasmaLean.Design.CircularWallClockTravel
public import PlasmaLean.Design.CircularWallSectionChart

/-! # Separation of a suspended section from the central clock face -/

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

theorem section_cover (pos : ∀ a u, 0 < i.R a u)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V) (k : ℤ) :
    range i.toTestFace.map ⊆ sweepRange i.Y i.sectionCurve 0 k := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  let w := turnAngle v
  let s := u-w*i.ω
  have path : Path i.Y (2*π) (i.sectionCurve s) (i.sectionPath s) := by
    refine ⟨rfl,?_⟩
    intro t _
    obtain ⟨p,d⟩ := i.section_speed pos s t
    have m : point (t,i.sectionPath s t) ∈ V := by
      rw [i.section_point]
      exact sub (mem_range_self _)
    exact ⟨d,(speed_analytic vac m p).contDiffAt⟩
  have eq : track i.Y (i.sectionCurve s) w = slice i.R i.z (u,w) := by
    rw [track_eq path (Ioo_subset_Icc_self (turn_open v))]
    simp [sectionPath,slice,s,w]
  refine ⟨(k*v-s,v),?_⟩
  change cylPoint (1+(suspend (track i.Y) i.sectionCurve (0/(2*π)) (k*v-(k*v-s)) v).1) v
    (suspend (track i.Y) i.sectionCurve (0/(2*π)) (k*v-(k*v-s)) v).2 = _
  have per : Function.Periodic (fun y => slice i.R i.z (u,y)) (2*π) := by
    intro y
    simp [slice,i.emb.per_φ_R,i.emb.per_φ_z]
  have red : slice i.R i.z (u,w) = slice i.R i.z (u,v) :=
    per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 v)
  simp only [suspend,zero_div,mul_zero,sub_zero,sub_sub_cancel]
  rw [show track i.Y (i.sectionCurve s) (turnAngle v) = slice i.R i.z (u,v) from
    eq.trans red,cyl_position]
  exact point_slice i.R i.z (u,v)

theorem clock_apart (pos : ∀ a u, 0 < i.R a u)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V) {Z : ℝ → Plane}
    (tr : ∀ x, Travels V i.Y (2*π) (Z x)) (pz : ∀ x, 0 < 1+(Z x).1)
    (dis : Disjoint (range Z) (range i.sectionCurve)) (β : ℝ) (k : ℤ) :
    Disjoint (sweepRange i.Y Z (2*π*β) k) (range i.toTestFace.map) := by
  have t (x) : Travels V i.Y (2*π) (i.sectionCurve x) := (i.section_travel pos vac sub x).1
  have p (x) : 0 < 1+(i.sectionCurve x).1 := by
    simpa [sectionCurve,sectionPath] using pos x 0
  exact (sweep_apart vac tr t dis k (sweep_properties (α := (2*π*β)/(2*π)) vac tr pz).1
    (sweep_properties (α := 0/(2*π)) vac t p).1).mono_right (i.section_cover pos vac sub k)

end ClockFace
end PlasmaLean.Circular.Construction.Flow.Persist
