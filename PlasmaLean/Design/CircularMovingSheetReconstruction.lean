/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheetFlux

/-! # Reconstructing an annular vacuum field from its two sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace

variable (i : CurvedFace)

open Newtonian

open Metric

theorem annular_representation (j : CurvedFace)
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (cj : IsCompact (closure (core j.R j.z))) (ci : IsCompact (closure (core i.R i.z)))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    {B : Space → Space} (cb : ContDiff ℝ 1 B)
    (div : ∀ x ∈ core i.R i.z \ core j.R j.z, fieldDiv B x = 0)
    (curl : ∀ x ∈ core i.R i.z \ core j.R j.z, fieldCurl B x = 0)
    (tj : TangentTrace j.R j.z B) (ti : TangentTrace i.R i.z B) :
    EqOn B (i.terminatingField B - j.terminatingField B) (j.annulus i) := by
  intro y hy
  obtain ⟨δ,pd,sub⟩ := Metric.isOpen_iff.mp (j.annulus_open i) y hy
  have bd (x) (hx : x ∉ j.annulus i) : δ ≤ ‖x-y‖ := by
    by_contra! h
    exact hx (sub (by rwa [mem_ball,dist_eq_norm]))
  have bj (q) : δ ≤ ‖j.toTestFace.map q-y‖ := by
    apply bd
    intro h
    apply h.2
    rw [j.closure_core_eq oj]
    exact Or.inr (mem_range_self q)
  have bi (q) : δ ≤ ‖i.toTestFace.map q-y‖ :=
    bd _ fun h => pathComponentIn_subset h.1 (mem_range_self q)
  apply ext_inner_right ℝ
  intro v
  have lim := density_limit y (u := fun x => ⟪B x,v⟫) (cb.continuous.inner continuous_const)
  apply mul_left_cancel₀ (neg_ne_zero.mpr mass_pos.ne')
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  let D := core i.R i.z \ core j.R j.z
  let K := (pole univ y hr).Y
  have eq : EqOn (fieldDiv (tensor B K v)) (fun x => ⟪B x,v⟫ * -Newtonian.density y r x) D := by
    intro x hx
    rw [tensor_div (cb.differentiable one_ne_zero x)
      ((pole univ y hr).cy.differentiable one_ne_zero x) (curl x hx) (pole_curl y hr x)
      (div x hx),pole_div]
    rfl
  have mo : MeasurableSet D := by
    have op (a : CurvedFace) : IsOpen (core a.R a.z) :=
      a.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
    exact (op i).measurableSet.diff (op j).measurableSet
  have ga := shell_gauss j i oj oi cj ci axis nest (tensor_reg cb (pole univ y hr).cy v)
  rw [setIntegral_congr_fun mo eq,
    j.sheet_flux cb.continuous tj hr (fun q => rd.le.trans (bj q)),
    i.sheet_flux cb.continuous ti hr (fun q => rd.le.trans (bi q))] at ga
  have ed : (∫ x in D, ⟪B x,v⟫ * -Newtonian.density y r x) = ∫ x, ⟪B x,v⟫ * -Newtonian.density y r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have off : x ∉ j.annulus i := fun h => hx ⟨h.1,fun m => h.2 (subset_closure m)⟩
    simp [density_zero hr (rd.le.trans (bd x off))]
  rw [← ed,ga,Pi.sub_apply,inner_sub_left]
  ring

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
