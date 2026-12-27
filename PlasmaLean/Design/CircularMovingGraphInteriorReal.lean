/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorPatch
public import PlasmaLean.Design.CircularMovingGraphInteriorHit
public import PlasmaLean.Design.CircularMovingGraphInteriorDisks
import all PlasmaLean.Design.CircularMovingGraphInteriorDisks

/-! # Uniform complex patches for interior returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress
open RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy


namespace InteriorSeed
variable {p : Poly} (s : InteriorSeed p)

theorem return_near (vac : VacuumField domain (target p)) {e : ℝ} (pe : 0 < e) :
    ∀ᶠ B in fields (target p) s.region, s.Dynamics B →
      ∀ t, dist (s.lift B (t,s.f t)) (s.d.chart.R (t,s.f t)) < e := by
  let g := fun t => (t,s.f t)
  let K := g '' Icc (0:ℝ) (2*π)
  have cp : IsCompact K := isCompact_Icc.image (continuous_id.prodMk s.af.continuous)
  have close : ∀ᶠ B in fields (target p) s.region, ∀ q ∈ K,
      dist (s.lift B q) (s.d.chart.R q) < e := by
    apply compact_disk_ev cp
    rintro _ ⟨t,_,rfl⟩
    have m : g t ∈ strip s.d := s.ins (by simpa [g,band] using s.rad)
    have o := profile_image s.d s.rad s.pf s.eq s.ins t
    have la : s.d.chart.C (g t) ∈ range s.d.Z := by rw [← s.eq]; exact mem_range_self t
    have lim := (return_lift_c1 s.d s.tor s.launch vac isOpen_thickening
      (self_subset_thickening s.pd _) m o la).1
    obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
    have r := (chart _ m).2.2.1.continuousAt.tendsto.comp
      (tendsto_snd (f := fields (target p) s.region))
    exact (lim.dist r).eventually (gt_mem_nhds (by simpa using pe))
  filter_upwards [close] with B h dyn t
  have per : Function.Periodic (fun x => dist (s.lift B (g x)) (s.d.chart.R (g x))) (2*π) := by
    intro x
    have z : g (x+2*π) = g x + ((2*π,0) : Plane) := by simp [g,s.pf x]
    simp only [z,lift,dyn.2.2.1,(chart_periodic s.d _).2,dist_add_right]
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  have k := h _ (mem_image_of_mem g (Ico_subset_Icc_self hn))
  rwa [per.sub_zsmul_eq n] at k

theorem patches (vac : VacuumField domain (target p)) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ B in fields (target p) s.region, s.Dynamics B →
      ∃ P q, HolPatch (band s.f s.r) (s.lift B) (area s.d B) P q ∧
        ∀ t : ℝ, ∀ y ∈ closedBall (embedPoint (t,s.f t)) a, RotationSeries.Patch P q y C := by
  obtain ⟨r,M,pr,pm,disks⟩ := perturbed_disks s.d s.tor s.launch vac s.pd
    s.af.continuous s.rad s.pf s.eq s.ins
  obtain ⟨a,C,e,pa,pc,pe,get⟩ := near_patch pr pm
  refine ⟨a,C,pa,pc,?_⟩
  filter_upwards [disks,s.return_near vac pe] with B disk near dyn
  specialize near dyn
  obtain ⟨_,_,deg,turn,ar⟩ := dyn
  have tw := fun q h => (turn q h).2
  refine get s.rad s.af.continuous s.pf (fun q h => (tw q h).2.2.1) deg ar ?_ (disk tw)
  intro t
  have out := profile_image s.d s.rad s.pf s.eq s.ins t
  have launch : s.d.chart.C (s.d.chart.R (t,s.f t)) ∈ range s.d.Z := by
    obtain ⟨_,_,_,_,g,inside,act,_,ran⟩ := lifted_graph s.d
    have u := (profile s.d s.rad s.pf s.eq s.ins).2 _ (inside (g.H.symm t))
      (ran ▸ mem_range_self (f := s.d.chart.C ∘ g.X) (g.H.symm t))
    have z : (g.X (g.H.symm t)).1 = t := g.H.apply_symm_apply t
    rw [z] at u
    rw [show (t,s.f t) = g.X (g.H.symm t) from Prod.ext z.symm u.symm,act,← ran]
    exact mem_range_self _
  have eq := (profile s.d s.rad s.pf s.eq s.ins).2 _ out launch
  refine ⟨(s.d.chart.R (t,s.f t)).1,?_⟩
  rw [← eq,Prod.mk.eta]
  exact near t

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
