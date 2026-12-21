/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter

/-! # The suspended surface depends only on the launch range -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem sweep_mem {Z : ℝ → Plane} {ω : ℝ} {k : ℤ} {v : Space} :
    v ∈ sweepRange W Z ω k ↔
      ∃ u ∈ range Z, ∃ φ : ℝ, point (φ,track W u (turnAngle φ)) = v := by
  constructor
  · rintro ⟨⟨y,φ⟩,rfl⟩
    exact ⟨_,mem_range_self (k*φ-y-turnAngle φ*(ω/(2*π))),φ,(cyl_position _ _).symm⟩
  · rintro ⟨_,⟨u,rfl⟩,φ,rfl⟩
    refine ⟨(k*φ-(u+turnAngle φ*(ω/(2*π))),φ),?_⟩
    simp only [torusMap,suspend,sub_sub_cancel,add_sub_cancel_right]
    exact cyl_position _ _

theorem original_range (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q)
    {Z : ℝ → Plane} (eq : range Z = range d.Z) (ω : ℝ) :
    sweepRange W Z ω d.k = range (torusMap R z) := by
  obtain ⟨g,ag,right,left⟩ := labels a
  apply Subset.antisymm
  · intro y hy
    rw [sweep_mem,eq,← slice_range d inside] at hy
    obtain ⟨_,⟨u,rfl⟩,v,rfl⟩ := hy
    let w := turnAngle v
    let s := a.A (u,0)
    have path := winding_path h ak a pr ag right vac cov val s
    have init : g (s,0) = u := left (u,0)
    rw [init] at path
    have e := track_eq path (Ioo_subset_Icc_self (turn_open v))
    let l := g (s+w*x,w)
    have per : Function.Periodic (fun y => slice R z (l,y)) (2*π) := by
      intro y
      have tor := h.2.1 1 one_pos
      simp [slice,tor.per_φ_R,tor.per_φ_z]
    have red : slice R z (l,w) = slice R z (l,v) := per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 v)
    rw [show track W (slice R z (u,0)) (turnAngle v) = slice R z (l,v) from e.trans red]
    exact ⟨(l,v),(point_slice R z (l,v)).symm⟩
  · intro y hy
    rw [sweep_mem,eq]
    exact sweep_mem.mp (sweep_cover d inside h ak a pr vac cov val hy)

end Persist

end PlasmaLean.Circular.Construction.Flow
