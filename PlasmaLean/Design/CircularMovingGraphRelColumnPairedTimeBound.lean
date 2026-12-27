/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedSlice

/-! # Time integral of the two-point angular estimate -/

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

namespace Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {W W' : ℝ → Y × Y → ℝ} {η P₀ L₀ α a b : ℝ} {S : Set Y}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

def launchEntropy (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (a b η : ℝ)
    (W : ℝ → Y × Y → ℝ) :=
  ∫ x, W 0 x * phi (radius η x.1) (increment η (averagedStart l r₀ Z i a b) x)

theorem upper_time (test : Test T η P₀ L₀ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (p : 0 < α) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 < a) (pb : 0 < b) (q : 2*b ≤ η)
    (j : JointInt T (upperTerms r Q i α a b η P₀ L₀ W W')) :
    -launchEntropy l r₀ Z i a b η W ≤ total T (upperTerms r Q i α a b η P₀ L₀ W W') := by
  have law₀ := realized_paired r src i law pa pb η (radius_smooth η) (radius_pos η)
    (radius_radial η) test.continuous test.continuous_dt
    (test.compact.prod test.compact) test.off test.time test.terminal
    (fun t ht x o => q.trans (test.center t ht x o)) test.smooth
  rw [launchEntropy,← law₀.law]
  unfold JointInt at j
  refine integral_mono_ae law₀.time j.integral_prod_left ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,j.prod_right_ae] with t ht v
  exact upper_slice r test i src p pa pb (by linarith) (Ioc_subset_Icc_self ht) v

def smoothedIntegral (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b η : ℝ)
    (W W' : ℝ → Y × Y → ℝ) :=
  total T (fun t => principal α η (W t) (W' t) (speciesFlow r i t) (averaged r i a b t)
    (sweep (slice (Q i) t) (rectangle a b)))

def driftIntegral (i : Fin 6) (a b η : ℝ) (W : ℝ → Y × Y → ℝ) :=
  total T (fun t x => W t x * |increment η
    (driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t)) x|)

def spinIntegral (i : Fin 6) (α a b η : ℝ) (W : ℝ → Y × Y → ℝ) :=
  total T (fun t => spinResidual η (W t)
    (spinError (speciesPhase r i t) (rectangle a b) (softRate α b)))

theorem Test.weight_int (test : Test T η P₀ L₀ S W W') : JointInt T W :=
  (Confined.joint_cont test.continuous).joint (test.compact.prod test.compact)
    (fun t h x l => (test.off t h x l).1)

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
