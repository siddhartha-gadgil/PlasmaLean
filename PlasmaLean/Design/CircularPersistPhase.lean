/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDynamics

/-! # Analytic parametrization of the central lift with a fixed phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem phased (d : SectionWitness F R z ι) :
    ∃ (τ s r : ℝ) (E : Plane → Plane) (g : InvariantGraph τ s r E) (α : ℝ),
      (∀ t, g.X t ∈ strip d) ∧ (∀ t, d.chart.R (g.X t) = g.X (t+d.Ω)) ∧
      (∀ t, d.chart.C (g.X t) = d.Z (t+α)) ∧ AnalyticOnNhd ℝ g.X univ := by
  obtain ⟨τ,s,r,E,g,ins,eq,py,im⟩ := lifted_graph d
  obtain ⟨_,_,_,_,reg⟩ := signed_chart d
  let Y := d.chart.C ∘ g.X
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun t =>
    (reg _ (ins t)).1.continuousAt.comp g.smooth.continuous.continuousAt
  have iy (t) : F.returnMap (Y t) = Y (t+d.Ω) :=
    (d.chart.action _ _ (Ioo_subset_Icc_self (ins t))).trans (congrArg d.chart.C (eq t))
  have ret (t) : F.returnMap (d.Z t) = d.Z (t+d.Ω) := by
    simpa only [mul_div_cancel₀ _ two_pi_pos.ne'] using d.turn.rot t
  have mem : Y 0 ∈ range d.Z := im ▸ (mem_range_self (f := Y) 0)
  obtain ⟨α,hα⟩ := mem
  have phase (t : ℝ) : d.chart.C (g.X t) = d.Z (t+α) := by
    simpa only [zero_add,add_comm α t,Y,Function.comp_apply] using
      (orbit_equal d.irr d.turn.cont cy d.per py ret iy hα t).symm
  refine ⟨τ,s,r,E,g,α,ins,eq,phase,?_⟩
  intro t _
  obtain ⟨ac,nd,_⟩ := reg _ (ins t)
  obtain ⟨D,ad,left,_⟩ := inverse_chart ac nd
  rw [phase] at ad
  have az : AnalyticAt ℝ (fun t => d.Z (t+α)) t :=
    (d.analytic_section d.has_competitor _ (mem_univ _)).comp
      (f := fun t => t+α) (analyticAt_id.add analyticAt_const)
  apply (ad.comp (f := fun t => d.Z (t+α)) az).congr
  filter_upwards [g.smooth.continuous.continuousAt.eventually left] with u hu
  simpa only [Function.comp_apply,phase] using hu

end PlasmaLean.Circular.Construction.Flow.Persist
