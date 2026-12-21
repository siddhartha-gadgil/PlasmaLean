/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepSeparate

/-! # The prescribed pressure trace sweeps the original surface -/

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

theorem sweep_cover (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q) :
    range (torusMap R z) ⊆ sweepRange W d.Z 0 d.k := by
  obtain ⟨g,ag,right,left⟩ := labels a
  rintro _ ⟨⟨u,v⟩,rfl⟩
  let w := turnAngle v
  let s := a.A (u,w)-w*x
  have path := winding_path h ak a pr ag right vac cov val s
  obtain ⟨m,hm⟩ := (slice_range d inside).subset (mem_range_self (g (s,0)))
  have e := track_eq path (Ioo_subset_Icc_self (turn_open v))
  have eq : track W (d.Z m) w = slice R z (u,w) := by
    rw [hm]
    rw [e]
    simp [relabel,s,w,left (u,turnAngle v)]
  refine ⟨(d.k*v-m,v),?_⟩
  change cylPoint (1+(suspend (track W) d.Z (0/(2*π)) (d.k*v-(d.k*v-m)) v).1) v
    (suspend (track W) d.Z (0/(2*π)) (d.k*v-(d.k*v-m)) v).2 = _
  have per : Function.Periodic (fun y => slice R z (u,y)) (2*π) := by
    intro y
    have tor := h.2.1 1 one_pos
    simp [slice,tor.per_φ_R,tor.per_φ_z]
  have red : slice R z (u,w) = slice R z (u,v) := per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 v)
  simp only [suspend,zero_div,mul_zero,sub_zero,sub_sub_cancel]
  rw [show track W (d.Z m) (turnAngle v) = slice R z (u,v) from eq.trans red,cyl_position]
  exact point_slice R z (u,v)

end Persist

end PlasmaLean.Circular.Construction.Flow
