/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellFluxEqual

/-! # Preservation of zero circulation on nearby tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open Stress

variable {R z A b : ℝ → ℝ → ℝ} {W : Space → Space} {U : Set Space}

theorem flux_move (i : EmbeddedTorus R z) (o : EmbeddedTorus A b)
    (eq : range (torusMap R z) = range (torusMap A b))
    (dom : range (torusMap R z) ⊆ domain) (vac : VacuumField U W)
    (sub : range (torusMap R z) ⊆ U) (zero : meridional (torusMap R z) W 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      C1Move (torusMap A b) (torusMap S w) δ → ∀ φ, meridional (torusMap S w) W φ = 0 := by
  have mer := flux_equal i o eq dom vac sub zero
  rw [eq] at sub
  obtain ⟨δ,pd,inc⟩ := o.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open
    vac.isOpen sub
  refine ⟨δ,pd,?_⟩
  intro S w j near φ
  let K := torusMap A b
  let Y := torusMap S w
  let H := fun q : Plane => K (q.2,0) + q.1 • (Y (q.2,0) - K (q.2,0))
  have ck : ContDiff ℝ 2 K := o.toPeriodicC2Torus.contDiff_torusMap
  have cy : ContDiff ℝ 2 Y := j.toPeriodicC2Torus.contDiff_torusMap
  have ch : ContDiff ℝ 2 H := by unfold H; fun_prop
  have per (s t : ℝ) : H (s,t+2*π) = H (s,t) := by
    have p : K (t+2*π,0) = K (t,0) := by
      simpa [K,Prod.mk_add_mk] using o.periodicTorus.torusMap_add_θ (t,0)
    have p' : Y (t+2*π,0) = Y (t,0) := by
      simpa [Y,Prod.mk_add_mk] using j.periodicTorus.torusMap_add_θ (t,0)
    simp only [H,p,p']
  have mem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : H (s,t) ∈ U := by
    apply inc
    apply Metric.closedBall_subset_cthickening (mem_range_self (t,0))
    rw [Metric.mem_closedBall,dist_eq_norm]
    change ‖K (t,0) + s • (Y (t,0)-K (t,0)) - K (t,0)‖ ≤ δ
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (near (t,0)).1
  have e := CoilControl.periodic_homotopy vac vac.isOpen ch per mem
  have bottom (t : ℝ) : H (0,t) = K (t,0) := by simp [H]
  have top (t : ℝ) : H (1,t) = Y (t,0) := by simp [H]
  simp only [bottom,top] at e
  have cover (q : Plane) : torusMap S w q ∈ U := by
    apply inc
    apply Metric.closedBall_subset_cthickening (mem_range_self q)
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (near q).1
  refine (j.toPeriodicC2Torus.poloidalPeriod_eq_of_curl_eq_zero vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero cover φ 0).trans ?_
  change meridional (torusMap S w) W 0 = 0
  rw [meridian_eq j]
  rw [meridian_eq o] at mer
  exact e.trans mer

end PlasmaLean.Circular.Construction.Flow.Persist
