/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevySums

/-! # Uniform continuity controls the largest truncated increment -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

def jump (X : I → Ω → ℝ) (e : v ≤ w) (n j : ℕ) (z : Ω) :=
  X (point e n (j+1)) z - X (point e n j) z

def peak (X : I → Ω → ℝ) (e : v ≤ w) (n : ℕ) : Ω → ℝ :=
  (Finset.range (n+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun j z => min 1 ‖jump X e n j z‖)

theorem peak_ge (X : I → Ω → ℝ) (e : v ≤ w) (h : j < n+1) (z : Ω) :
    min 1 ‖jump X e n j z‖ ≤ peak X e n z :=
  Finset.le_sup' (fun j z => min 1 ‖jump X e n j z‖) (Finset.mem_range.mpr h) z

theorem peak_nonneg (X : I → Ω → ℝ) (e : v ≤ w) (n : ℕ) (z : Ω) :
    0 ≤ peak X e n z :=
  le_trans (le_min (by norm_num) (norm_nonneg _)) (peak_ge X e (Nat.succ_pos n) z)

theorem peak_le (X : I → Ω → ℝ) (e : v ≤ w) (n : ℕ) (z : Ω) : peak X e n z ≤ 1 :=
  (Finset.sup'_le_iff _ _ (a:=fun _ : Ω => (1:ℝ))).mpr
    (fun _ _ _ => min_le_left ..) z

theorem Law.peak_meas (p : Law μ ℱ X c) (e : v ≤ w) (n : ℕ) : Measurable (peak X e n) := by
  have r (t : I) : Measurable (X t) := ((p.process.adapted.stronglyAdapted t).mono (ℱ.le t)).measurable
  exact Finset.measurable_sup' _ fun j _ =>
    measurable_const.min ((r (point e n (j+1))).sub (r (point e n j))).norm

theorem peak_limit (X : I → Ω → ℝ) (e : v ≤ w) {z : Ω}
    (d : Continuous (fun t => X t z)) : Tendsto (fun n => peak X e n z) atTop (𝓝 0) := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨δ,r,q⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous d) (ε/2) (half_pos h)
  filter_upwards [(width_limit v w).eventually (gt_mem_nhds r)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (peak_nonneg ..)]
  apply lt_of_le_of_lt _ (half_lt_self h)
  unfold peak
  erw [Finset.sup'_apply]
  apply (Finset.sup'_le_iff ..).mpr
  intro j hj
  apply le_trans (min_le_right _ _)
  rw [jump,←dist_eq_norm]
  apply (q (a:=point e n (j+1)) (b:=point e n j) ?_).le
  rwa [Subtype.dist_eq,Real.dist_eq,point_step e (Finset.mem_range.mp hj),
    abs_of_nonneg (width_nonnegative e _)]

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
