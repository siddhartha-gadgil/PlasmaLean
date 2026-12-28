/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossScenarios

/-! # At launch every thermal species with positive stock crosses in some directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross
open Column

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

theorem launch_present (i : PulseSpecies) :
    ∃ p : Space, 0 < density x (position i) (0,p) := by
  have z : (0:ℝ) ∈ I := by norm_num [I]
  let j := (position i).castSucc.castSucc
  have e := (inventory x j).eval 0 z (fun _ => 1) measurable_const
  rw [show speciesLaw x j 0 = _ from Operation.population x z (position i),
    integral_const,smul_eq_mul,mul_one,SI.pop_number,SI.System.launch_number] at e
  by_contra! h
  have q (p : Space) : (inventory x j).f 0 p * 1 = 0 := by
    have t := h p
    unfold density at t
    rw [mul_one]
    exact (mul_eq_zero.mp (le_antisymm t (density_nonneg x _ z p))).resolve_left
      (by positivity)
  rw [show (fun p => (inventory x j).f 0 p * 1) = fun _ => 0 from funext q,integral_zero] at e
  cases i <;> norm_num [launchShare] at e

theorem present_normal (i : PulseSpecies) {N : Space} (hn : N ≠ 0) :
    ∃ p : Space, 0 < density x (position i) (0,p) ∧
      ⟪SI.speed (position i) p,N⟫ ≠ 0 := by
  obtain ⟨p,hp⟩ := launch_present x i
  suffices ∃ u : Space, 0 < density x (position i) (0,u) ∧ ⟪u,N⟫ ≠ 0 by
    obtain ⟨u,hu,h⟩ := this
    refine ⟨u,hu,?_⟩
    rw [SI.speed,Capped.speedField,real_inner_smul_left,real_inner_smul_left]
    exact mul_ne_zero light_pos.ne' (mul_ne_zero (inv_ne_zero
      (Capped.shell_pos (SI.rest_pos _) _).ne') h)
  by_cases e : ⟪p,N⟫ = 0
  · have c : Continuous (fun t : ℝ => density x (position i) (0,p + t • N)) :=
      (density_cont x _).comp (by fun_prop)
    have u := c.continuousWithinAt (x:=0) (s:=Ioi 0)
    have q : 0 < density x (position i) (0,p+(0:ℝ) • N) := by simpa using hp
    have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,m⟩ := (a.and (u.eventually (lt_mem_nhds q))).exists
    refine ⟨_,m,?_⟩
    rw [inner_add_left,e,zero_add,real_inner_smul_left]
    exact mul_ne_zero (ne_of_gt ht) (real_inner_self_pos.mpr hn).ne'
  exact ⟨p,hp,e⟩

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
