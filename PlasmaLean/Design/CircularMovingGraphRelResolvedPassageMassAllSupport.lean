/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllOne

/-! # Post-birth normal velocities and integrated populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {k : Preparation}

theorem one_normal (x : Zone k c 1) (i : Fin 4) {N : Space} (hn : N ≠ 0) :
    ∃ p : Space, 0 < Gross.density x i (1,p) ∧
      ⟪SI.speed i p,N⟫ ≠ 0 := by
  obtain ⟨p,hp⟩ := occupied_momentum x i
  suffices ∃ u : Space, 0 < Gross.density x i (1,u) ∧ ⟪u,N⟫ ≠ 0 by
    obtain ⟨u,hu,h⟩ := this
    refine ⟨u,hu,?_⟩
    rw [SI.speed,Cuts.Capped.speedField,real_inner_smul_left,real_inner_smul_left]
    exact mul_ne_zero light_pos.ne' (mul_ne_zero (inv_ne_zero
      (Cuts.Capped.shell_pos (SI.rest_pos _) _).ne') h)
  by_cases e : ⟪p,N⟫ = 0
  · have c : Continuous (fun t : ℝ => Gross.density x i (1,p + t • N)) :=
      (Gross.density_cont x _).comp (by fun_prop)
    have u := c.continuousWithinAt (x:=0) (s:=Ioi 0)
    have q : 0 < Gross.density x i (1,p+(0:ℝ) • N) := by simpa using hp
    have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,m⟩ := (a.and (u.eventually (lt_mem_nhds q))).exists
    refine ⟨_,m,?_⟩
    rw [inner_add_left,e,zero_add,real_inner_smul_left]
    exact mul_ne_zero (ne_of_gt ht) (real_inner_self_pos.mpr hn).ne'
  exact ⟨p,hp,e⟩

theorem mass_one (x : Zone k c 1) (i : Fin 4) {p : Space} (h : 0 < Gross.density x i (1,p))
    {ρ : ℝ} (r : 0 < ρ) :
    0 < ∫⁻ t in I, Gross.phase x i t (ball p ρ) := by
  let u := Gross.density x i (1,p)/2
  have pu : 0 < u := half_pos h
  have m : ∀ᶠ z in 𝓝 ((1:ℝ),p), u < Gross.density x i z :=
    (Gross.density_cont x i).continuousAt.eventually (lt_mem_nhds (half_lt_self h))
  obtain ⟨δ,pδ,g⟩ := Metric.eventually_nhds_iff.mp m
  let T := min (δ/2) 1
  let R := min δ ρ
  have e : 0 < T := lt_min (half_pos pδ) (by norm_num)
  have j : 0 < R := lt_min pδ r
  have subset : Icc (1:ℝ) (1+T) ⊆ I := by
    apply Icc_subset_Icc (by norm_num : (0:ℝ) ≤ 1)
    linarith [show T ≤ 1 from min_le_right _ _]
  have lower : 0 < ∫⁻ _ in Icc (1:ℝ) (1+T), ∫⁻ _ in ball p R, ENNReal.ofReal u := by
    rw [setLIntegral_const,setLIntegral_const,Real.volume_Icc,add_sub_cancel_left]
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr pu).ne'
      (measure_ball_pos volume p j).ne').ne' (ENNReal.ofReal_pos.mpr e).ne'
  refine lower.trans_le ((setLIntegral_mono' measurableSet_Icc ?_).trans
    (lintegral_mono_set subset))
  intro t ht
  rw [Gross.phase,withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_mono' measurableSet_ball ?_).trans
    (lintegral_mono_set (ball_subset_ball (min_le_right δ ρ)))
  intro z hz
  apply ENNReal.ofReal_le_ofReal
  refine (g (y:=(t,z)) ?_).le
  rw [Prod.dist_eq]
  refine max_lt ?_ ((mem_ball.mp hz).trans_le (min_le_left _ _))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact ((sub_le_iff_le_add'.mpr ht.2).trans (min_le_left _ _)).trans_lt (half_lt_self pδ)

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
