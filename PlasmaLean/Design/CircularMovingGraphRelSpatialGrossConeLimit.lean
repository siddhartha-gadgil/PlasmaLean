/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeApprox

/-! # Sharp causal cones by dominated convergence on each spatial slice -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


structure Exhausts (D : Set Space) (a b : ℝ) (w : ℕ → ℝ × Space → ℝ) : Prop where
  test : ∀ n, Probe D a b (w n)
  unit : ∀ n z, w n z ∈ Icc (0:ℝ) 1
  full : ∀ t, ∀ x ∈ safe D b t, ∀ᶠ n : ℕ in atTop, w n (t,x) = 1
  zero : ∀ t, ∀ x ∉ safe D b t, ∀ n, w n (t,x) = 0

theorem exhaust (D : Set Space) (a b : ℝ) : ∃ w, Exhausts D a b w := by
  let δ (n : ℕ) := (1:ℝ)/(n+1)
  have k : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have p (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose w c u z e using (fun n => approx D a b (p n))
  refine ⟨w,c,u,?_,fun t x h n => z n (t,x) (le_of_not_gt h)⟩
  intro t x hx
  have h : (0:ℝ) < margin D b (t,x) := hx
  filter_upwards [k.eventually (gt_mem_nhds (show 0 < margin D b (t,x)/4 by positivity))] with n hn
  exact e n (t,x) (by linarith only [show δ n < margin D b (t,x)/4 from hn])

variable {w : ℕ → ℝ × Space → ℝ}

theorem Exhausts.limit (v : Exhausts D a b w) (d : Regular D)
    (ht : t ∈ Icc a b) (m : Measurable (ρ t))
    (e : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M) :
    Tendsto (fun n => tested (w n) ρ t) atTop (𝓝 (Cuts.mass (safe D b t) ρ t)) := by
  let F (n : ℕ) (x : Space) := w n (t,x) * ρ t x
  have i : IntegrableOn (fun _ => M) D := integrableOn_const d.bd.measure_lt_top.ne
  have lim : Tendsto (fun n => ∫ x in D, F n x) atTop
      (𝓝 (∫ x in D, (safe D b t).indicator (ρ t) x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M) _ i
    · intro n
      filter_upwards [e] with x h
      dsimp only [F]
      rw [norm_mul,Real.norm_of_nonneg (v.unit n (t,x)).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (v.unit _ _).2).trans h
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      by_cases h : x ∈ safe D b t
      · filter_upwards [v.full t x h] with n hn
        dsimp only [F]
        rw [hn,one_mul,indicator_of_mem h]
      filter_upwards with n
      dsimp only [F]
      rw [v.zero t x h,zero_mul,indicator_of_notMem h]
    intro n
    exact ((smooth (v.test n).regular t).continuous.measurable.mul m).aestronglyMeasurable
  rw [setIntegral_indicator (safe_open D b t).measurableSet,
    inter_eq_self_of_subset_right (safe_sub D ht.2)] at lim
  exact lim.congr' (.of_forall fun n => (restrict_test ((v.test n).inside _ ht) ρ t).symm)

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
