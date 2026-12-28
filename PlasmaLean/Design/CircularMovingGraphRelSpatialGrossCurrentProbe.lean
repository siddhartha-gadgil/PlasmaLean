/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentRecord

/-! # Spatial vector probes recovering closed sets -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


def probeWeight (A : Set Space) (n : ℕ) (x : Space) : ℝ :=
  thickenedIndicator (δ := (1 : ℝ)/(n+1)) Nat.one_div_pos_of_nat A x

theorem probeWeight_lip (A : Set Space) (n : ℕ) :
    LipschitzWith ((1 : ℝ)/(n+1)).toNNReal⁻¹ (probeWeight A n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (lipschitzWith_thickenedIndicator (δ:=(1 : ℝ)/(n+1)) Nat.one_div_pos_of_nat A).dist_le_mul x y

theorem probeWeight_small (A : Set Space) (n : ℕ) (x : Space) : ‖probeWeight A n x‖ ≤ 1 := by
  unfold probeWeight
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast thickenedIndicator_le_one (δ:=(1 : ℝ)/(n+1)) Nat.one_div_pos_of_nat A x

theorem probeWeight_limit (a : IsClosed A) (x : Space) :
    Tendsto (fun n => probeWeight A n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x)) := by
  have h := thickenedIndicator_tendsto_indicator_closure
    (δseq:=fun n : ℕ => (1 : ℝ)/(n+1)) (fun _ => Nat.one_div_pos_of_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat A
  rw [a.closure_eq,tendsto_pi_nhds] at h
  have k := NNReal.continuous_coe.tendsto _ |>.comp (h x)
  by_cases e : x ∈ A
  · simpa only [probeWeight,Function.comp_def,indicator_of_mem e,NNReal.coe_one] using k
  simpa only [probeWeight,Function.comp_def,indicator_of_notMem e,NNReal.coe_zero] using k

def probe (A : Set Space) (n : ℕ) (w : Space) : Field where
  v := ⟨fun x => probeWeight A n x • w, (probeWeight_lip A n).continuous.smul continuous_const⟩
  L := (((1 : ℝ)/(n+1)).toNNReal⁻¹ : ℝ≥0) * ‖w‖
  pos := by positivity
  lip x y := by
    change ‖probeWeight A n x • w - probeWeight A n y • w‖ ≤ _
    rw [← sub_smul,norm_smul,mul_right_comm _ ‖w‖]
    exact mul_le_mul_of_nonneg_right ((probeWeight_lip A n).norm_sub_le x y) (norm_nonneg _)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
