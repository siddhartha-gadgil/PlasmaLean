/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeTransport

/-! # Integrable controls and derivatives of moment representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

theorem bound (b : Kinetic.Bounds T C L P u₀ g)
    (bd : ∀ᵐ z ∂Planar.slab T, ‖E z‖ ≤ D ∧ ‖B z‖ ≤ D)
    (rate : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i)) (d : Calibrated) (e : ℝ)
    (hf : Kinetic.Probe f) (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    ∃ h : ℝ → ℝ, Integrable h ∧ ∀ᵐ z ∂Planar.slab T,
      ‖state L g f ψ z‖ ≤ h z.2 ∧ ‖drift e L d P ν E B g f ψ z‖ ≤ h z.2 := by
  have pc : 0 ≤ C := le_trans ((b.phase 0).2 0 0).1 ((b.phase 0).2 0 0).2
  have q : Continuous f := continuous_prod_of_discrete_left.mpr fun i => (hf i).1.continuous
  obtain ⟨A,pa,h⟩ := probe_bound P C L q
  obtain ⟨V,pv,j⟩ := probe_bound P C L
    (((PiLp.continuous_apply 2 _ 2).comp Kinetic.velocity_cont).mul q)
  obtain ⟨W,pw,m⟩ := action_probe_bound e D P C pc hf rate
  obtain ⟨Q,pq,n⟩ := source_probe_bound d P C L pc hf
  refine ⟨fun x => V * ‖deriv ψ x‖ + (A+(W+Q))*‖ψ x‖,?_,?_⟩
  · exact (((s.continuous_deriv le_rfl).integrable_of_hasCompactSupport k.deriv).norm.const_mul V).add
      ((s.continuous.integrable_of_hasCompactSupport k).norm.const_mul _)
  filter_upwards [b.packed,bd] with z i u
  constructor
  · rw [state,norm_mul]
    exact (mul_le_mul_of_nonneg_right ((h _ i).trans (le_add_of_nonneg_right
      (add_nonneg pw pq))) (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  unfold drift
  dsimp only
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (j _ i) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (((norm_add_le _ _).trans (add_le_add
    (m _ i _ _ u.1 u.2) (n _ i))).trans (le_add_of_nonneg_left pa)) (norm_nonneg _)

theorem rep_derivative (x : ℝ) (p : 0 ≤ T) {r : ℝ → ℝ}
    (j : IntegrableOn r (Ioc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (representative x r) (r t) t := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae i.ae_hasDerivAt_integral]
    with t ht k
  apply ((k (by rw [uIcc_of_le p]; exact Ioc_subset_Icc_self ht) 0 left_mem_uIcc).const_add
    x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht.1] with s hs
  simp only [representative,prefixIntegral,intervalIntegral.integral_of_le (le_of_lt hs)]

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
