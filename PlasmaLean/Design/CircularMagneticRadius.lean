/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweptBoundary
public import PlasmaLean.Design.CircularAxisDistance

/-! # The inner radial scale of a swept magnetic boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}


/-- The physical radius is the infimum of distances to the axis over
the entire swept boundary, including the arcs between section hits. -/
def MagneticRadius (F : Flow p (2*π)) (a : ℝ) : Prop :=
  ∃ K : Set Plane, SectionRegion K ∧ F.returnMap '' frontier K = frontier K ∧
    (frontier K).Nonempty ∧
    (∀ z ∈ frontier K, F.u z 0 = z ∧ ∀ t ∈ Icc 0 (2*π),
      HasDerivAt (F.u z) (speed p t (F.u z t)) t ∧ 0 < 1+(F.u z t).1 ∧
      1/2 < angular t (target p (position t (F.u z t).1 (F.u z t).2))) ∧
    IsGLB {r | ∃ z ∈ frontier K, ∃ t ∈ Icc 0 (2*π),
      r = Metric.infDist (position t (F.u z t).1 (F.u z t).2) mirrorAxis} a

theorem magnetic_radius (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (nest : F.NestedSections) : ∃ a : ℝ, 0 < a ∧ MagneticRadius F a := by
  obtain ⟨K,δ,reg,inv,pos,arcs⟩ := F.swept_boundary hh hp nest
  have ne : (frontier K).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨⟨0,mem_of_mem_nhds reg.around⟩,?_⟩
    intro h
    obtain ⟨C,hC⟩ := reg.compact.isBounded.exists_norm_le
    have bad := hC (|C|+1,0) (h.symm ▸ mem_univ _)
    rw [Prod.norm_def,Real.norm_eq_abs] at bad
    linarith [(le_max_left _ _).trans bad,le_abs_self C,le_abs_self (|C|+1)]
  let S := {r | ∃ z ∈ frontier K, ∃ t ∈ Icc 0 (2*π),
      r = Metric.infDist (position t (F.u z t).1 (F.u z t).2) mirrorAxis}
  obtain ⟨z,hz⟩ := id ne
  have some : S.Nonempty := ⟨_,z,hz,0,⟨le_rfl,two_pi_pos.le⟩,rfl⟩
  have low : δ ∈ lowerBounds S := by
    rintro _ ⟨x,hx,t,ht,rfl⟩
    obtain ⟨bd,_,_,valid,_⟩ := (arcs x hx).2 t ht
    exact bd.trans (plane_le_radius t (F.u x t) valid)
  refine ⟨sInf S,pos.trans_le (le_csInf some low),K,reg,inv,ne,?_,isGLB_csInf some ⟨δ,low⟩⟩
  exact fun x hx => ⟨(arcs x hx).1,fun t ht => ((arcs x hx).2 t ht).2.2⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
