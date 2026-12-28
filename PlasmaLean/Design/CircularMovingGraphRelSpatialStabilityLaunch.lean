/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCompared

/-! # Launch moments for arbitrary supported neutral data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Rel.Transfer PhotonCost

theorem launch_int (tr : Traced r u) (i : Fin 6) {w : Space → ℝ} (c : ContDiff ℝ ∞ w) :
    Integrable (fun z => ∫ p, u 0 z (i,p) * w p) := by
  let b : ContDiffBump (0:Space) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let d : Every.Sensor := ⟨i,fun p => b p * w p,b.contDiff.mul c,
    b.hasCompactSupport.mul_right⟩
  apply (Every.read_int tr d 0).congr
  filter_upwards with z
  rw [Every.Sensor.read_eq]
  apply integral_congr_ae
  filter_upwards [species_ae (tr.support 0 z) i] with p h
  change (b p*w p) • u 0 z (i,p) = _
  by_cases y : p ∈ closedBall (0:Space) L
  · rw [b.one_of_mem_closedBall (closedBall_subset_closedBall
      (show L ≤ |L|+1 by linarith [le_abs_self L]) y),one_mul,smul_eq_mul,mul_comm]
  rw [h y,smul_zero,zero_mul]

theorem slot_int {v : Cell} (h : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → v y = 0)
    (i : Fin 6) {w : Space → ℝ} (c : Continuous w) :
    Integrable (fun p => v (i,p)*w p) := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn c.continuousOn
  have a := Measure.ae_count_iff.mp (L1.integrable_coeFn v).prod_right_ae i
  refine (a.norm.mul_const |C|).mono'
    (a.aestronglyMeasurable.mul c.aestronglyMeasurable) ?_
  filter_upwards [species_ae h i] with p hp
  rw [norm_mul]
  by_cases y : p ∈ closedBall (0:Space) L
  · exact mul_le_mul_of_nonneg_left ((b p y).trans (le_abs_self _)) (norm_nonneg _)
  rw [hp y,norm_zero,zero_mul,zero_mul]

theorem Compared.slot {v w : Cell} (a : Compared tol v w)
    (h : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → v y = 0)
    (k : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → w y = 0)
    (i : Fin 6) {f : Space → ℝ} (c : Continuous f) (p : ∀ y, 0 ≤ f y) :
    (∫ y, w (i,y)*f y) ∈ Icc ((1-tol)*(∫ y, v (i,y)*f y))
      ((1+tol)*(∫ y, v (i,y)*f y)) := by
  have m := slot_int h i c
  have n := slot_int k i c
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (m.const_mul _) n
    filter_upwards [species_ae a i] with y j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right j.1 (p y)
  apply integral_mono_ae n (m.const_mul _)
  filter_upwards [species_ae a i] with y j
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right j.2 (p y)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
