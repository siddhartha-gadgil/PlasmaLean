/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorDisk
public import PlasmaLean.Design.CircularPersistMeet

/-! # Intersection of perturbed graphs by magnetic action on a disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist
namespace InteriorSeed

variable {p : Poly} (s : InteriorSeed p) {B : Space → Space}

theorem disk_band {a : ℝ} (ma : ∀ t, s.d.Z t ∈ ball (0:Plane) a) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s.r ∧ MapsTo s.d.chart.C (band s.f r) (ball 0 a) := by
  let S := strip s.d ∩ s.d.chart.C ⁻¹' ball (0:Plane) a
  obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    exact inter_mem ((strip_open s.d).mem_nhds hq.1)
      ((chart q hq.1).1.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hq.2))
  have m (x) : (x,s.f x) ∈ copies S := by
    refine ⟨(x,s.f x),⟨s.ins (by simp [band,s.rad]),?_⟩,0,by simp⟩
    have e : s.d.chart.C (x,s.f x) ∈ range s.d.Z := by rw [← s.eq]; exact mem_range_self x
    obtain ⟨t,ht⟩ := e
    rw [mem_preimage,← ht]
    exact ma t
  obtain ⟨r,pr,inc⟩ := band_subset op s.af.continuous s.pf m
  refine ⟨min r s.r,lt_min pr s.rad,min_le_right _ _,?_⟩
  intro q hq
  obtain ⟨x,hx,k,rfl⟩ := inc (show q ∈ band s.f r from lt_of_lt_of_le (show |q.2-s.f q.1| < min r s.r from hq) (min_le_left _ _))
  have pc : Function.Periodic s.d.chart.C ((2*π,0) : Plane) := fun x => (chart_periodic s.d x).1
  rw [pc.zsmul k x]
  exact hx.2

/-- Intersection for degree-one graphs and their images on the section band.
The comparison graph of the unperturbed map need not be invariant. -/
theorem disk_intersection {a r : ℝ} (disk : ReturnDisk B a)
    (dyn : s.Dynamics B) (le : r ≤ s.r) (maps : MapsTo s.d.chart.C (band s.f r) (ball 0 a))
    {Y : ℝ → Plane} (cy : ContDiff ℝ 2 Y)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band s.f r)
    (py : ∀ t, 0 < deriv (fun u => (Y u).1) t) :
    let T := lifted s.d (back B (2*π))
    (∀ t, T (Y t) ∈ band s.f r) →
    (∀ t, 0 < deriv (fun u => (T (Y u)).1) t) →
    ∃ t u, T (Y t) = Y u := by
  intro T mz pz
  obtain ⟨_,_,dt,tw,ar⟩ := dyn
  have sub : band s.f r ⊆ band s.f s.r := fun _ m => lt_of_lt_of_le m le
  have cz : ContDiff ℝ 2 (T ∘ Y) := contDiff_iff_contDiffAt.mpr fun t =>
    (tw _ (sub (my t))).2.2.2.1.contDiffAt.comp t cy.contDiffAt
  have dz (t) : (T ∘ Y) (t+2*π) = (T ∘ Y) t + ((2*π,0):Plane) := by
    rw [Function.comp_apply,dy]
    exact dt _
  have reg := ar.2.2.2.2.1
  have an : AnalyticOnNhd ℝ (area s.d B) (band s.f r) :=
    fun q m => (reg _ (Or.inl (sub m))).1
  apply meet_of_action s.af s.pf an (fun _ m => (reg _ (Or.inl (sub m))).2) ar.1
    (cy.of_le (by norm_num)) (cz.of_le (by norm_num)) dy dz my mz py pz
  have pc : Function.Periodic s.d.chart.C ((2*π,0) : Plane) := fun x => (chart_periodic s.d x).1
  have pa : Function.Periodic (primitive (area s.d B) s.f) ((2*π,0):Plane) := by
    intro q
    have e (y : ℝ) : area s.d B (q.1+2*π,y) = area s.d B (q.1,y) := by simpa using ar.1 (q.1,y)
    simp [primitive,s.pf q.1,e]
  obtain ⟨A,ca,act⟩ := disk.potential (orient s.d)
  obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
  have cc (q) (m : q ∈ band s.f r) : ContDiffAt ℝ 2 s.d.chart.C q :=
    (chart q (s.ins (sub m))).1.contDiffAt
  apply chart_action_transfer (B := A) s.af.contDiff s.pf pa pc
    (fun q m => (primitive_regular s.af an m).1)
    (fun q m => (ca _ (maps m)).1) cc _ cy cz dy dz my mz
  · have eq : s.d.chart.C ∘ (T ∘ Y) = back B (2*π) ∘ (s.d.chart.C ∘ Y) :=
      funext fun t => (tw _ (sub (my t))).2.2.1.2.1
    rw [eq]
    exact (act _ (contDiff_iff_contDiffAt.mpr fun t => (cc _ (my t)).comp t cy.contDiffAt)
      (fun t => by rw [Function.comp_apply,dy]; exact pc _) (fun t => maps (my t))).symm
  · intro q m
    rw [(primitive_regular s.af an m).2,(ca _ (maps m)).2,area,mul_assoc]

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
