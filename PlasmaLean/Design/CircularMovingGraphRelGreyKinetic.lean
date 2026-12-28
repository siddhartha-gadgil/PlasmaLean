/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyEnergy

/-! # Uniform time control of the calibrated electron energy -/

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


namespace Grey


open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bath.Burn.Rel

variable (c : Rel.Control) {t : ℝ}

theorem kinetic (h : t ∈ Icc (0:ℝ) 10) : c.k t ∈ Ioo (16.74:ℝ) 31.65 :=
  (c.readout h).kinetic c.p.electrons.1 c.p.electrons.2.1

/-- A single slope bound for all the electron energy histories.
The units are keV per initial electron per second. -/
theorem slope (h : t ∈ Icc (0:ℝ) 10) : |c.slope*c.G t| ≤ 26 := by
  have j : c.slope ∈ Ioo 1 1.09 := c.p.slope
  have i := (c.r.intensity t h).1
  obtain ⟨a,b,k,d,_,m⟩ := c.r.bounds t h
  obtain ⟨l,u,q,_⟩ := c.s.transferred h
  have w : c.transfer t ∈ Icc 0 0.00652 := (c.s.counts h).1
  have p := c.p.helium.2.2
  have lower := mul_nonneg p.1 w.1
  have upper := mul_le_mul p.2 w.2 w.1 (by norm_num)
  have g : |c.G t| ≤ 23.6 := by
    unfold Rel.Control.G
    exact abs_le.mpr ⟨by linarith only [a,k,d,i,l,upper],
      by linarith only [m,b,i,u,q,lower]⟩
  rw [abs_mul,abs_of_pos (show 0 < c.slope by linarith only [j.1])]
  exact (mul_le_mul j.2.le g (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Clamping gives continuous coefficient extensions off the interval.
The source function itself is differentiated before this extension. -/
def clip (t : ℝ) := max 0 (min t 10)

theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 10 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_id (h : t ∈ Icc (0:ℝ) 10) : clip t = t := by
  rw [clip,min_eq_left h.2,max_eq_right h.1]

theorem clipped_k : Continuous (fun t => c.k (clip t)) := by
  have k : ContinuousOn c.k (Icc 0 10) :=
    fun _ h => (c.dk h).continuousAt.continuousWithinAt
  exact k.comp_continuous (show Continuous clip by unfold clip; fun_prop) clip_mem

theorem clipped_gross : Continuous (fun t => Gyro.gross c (clip t)) :=
  (Gyro.continuous_gross c).comp_continuous
    (show Continuous clip by unfold clip; fun_prop) clip_mem

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
