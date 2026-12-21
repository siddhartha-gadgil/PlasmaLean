/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermPatch


/-! # Regularity of an analytic periodic metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open Set Metric Filter Topology

open Real

theorem MetricData.regular_of_periodic (g : MetricData)
    (hol : ∀ F ∈ ({g.a,g.b,g.c,g.e} : Set Label), AnalyticOnNhd ℝ F univ)
    (pa : ∀ F ∈ ({g.a,g.b,g.c,g.e} : Set Label), ∀ x y, F (x+2*π,y) = F (x,y))
    (pu : ∀ F ∈ ({g.a,g.b,g.c,g.e} : Set Label), ∀ x y, F (x,y+2*π) = F (x,y))
    (hc : ∀ z, 0 < g.c z) (pd : ∀ z, 0 < g.det z) (pe : ∀ z, 0 < g.e z) :
    g.Regular := by
  refine ⟨(hol g.a (by simp)).continuous,(hol g.b (by simp)).continuous,
    (hol g.c (by simp)).continuous,(hol g.e (by simp)).continuous,hc,pd,pe,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  rw [zero_add] at hm hn
  let z := (x-m • (2*π), y-n • (2*π))
  have eq (F : Label) (h : F ∈ ({g.a,g.b,g.c,g.e} : Set Label)) : F (x,y) = F z := by
    have ha : Function.Periodic (fun t => F (t,y)) (2*π) := fun t => pa F h t y
    have hu : Function.Periodic (fun t => F (z.1,t)) (2*π) := pu F h z.1
    exact (((hu.zsmul n).sub_eq y).trans ((ha.zsmul m).sub_eq x)).symm
  refine ⟨z,⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,eq g.c (by simp),?_,
    eq g.e (by simp)⟩
  rw [MetricData.det,MetricData.det,eq g.a (by simp),eq g.b (by simp),eq g.c (by simp)]

end PlasmaLean.Circular.CoilControl.Newton
