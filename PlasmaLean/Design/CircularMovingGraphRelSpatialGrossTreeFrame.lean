/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGate

/-! # Carried phase snapshots and their finite event measures -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {U : Set (Space × Mark)} {φ ψ : Space → ℝ}

def frame (R : Measure (Tree.Path D)) (i : Fin 4) (t : ℝ) :=
  (R.restrict (present birth death t)).map (jointPoint i t)

instance finite_frame [IsFiniteMeasure R] : IsFiniteMeasure (frame R i t) := by
  unfold frame
  infer_instance

theorem frame_apply (m : MeasurableSet U) :
    frame R i t U = R {u | u ∈ present birth death t ∧ jointPoint i t u ∈ U} := by
  rw [frame,Measure.map_apply (jointPoint_meas _ _ _) m,
    Measure.restrict_apply (m.preimage (jointPoint_meas _ _ _)),inter_comm]
  rfl

theorem Microscopic.slice_iff (p : Microscopic D y i h R) :
    Slice D y i h R t ↔ frame R i t = Splice.observed D (cloud y i h) t := by
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i p.smooth p.nonneg
  constructor
  · intro z
    ext U m
    rw [frame_apply m,observed_apply q m,z U m]
  intro z U m
  rw [← frame_apply m,← observed_apply q m,z]

theorem Microscopic.finite_observed (p : Microscopic D y i h R) (e : t ∈ I) :
    IsFiniteMeasure (Splice.observed D (cloud y i h) t) := by
  have := p.paths.finite
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i p.smooth p.nonneg
  constructor
  rw [observed_apply q MeasurableSet.univ]
  simp only [preimage_univ,← q.real_mass]
  have k := p.paths.active t e _ MeasurableSet.univ
  rw [Clock.stock,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at k
  rw [← k]
  exact measure_lt_top _ _

structure GateTest (φ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  range : ∀ x, φ x ∈ Icc (0 : ℝ) 1

def readout (φ ψ : Space → ℝ) (z : Space × Mark) := φ z.1 * ψ z.2.2

theorem readout_cont (f : GateTest φ) (g : GateTest ψ) : Continuous (readout φ ψ) :=
  (f.smooth.continuous.comp continuous_fst).mul
    (g.smooth.continuous.comp continuous_snd.snd)

theorem readout_mem (f : GateTest φ) (g : GateTest ψ) (z : Space × Mark) :
    readout φ ψ z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (f.range _).1 (g.range _).1,
    (mul_le_mul_of_nonneg_left (g.range _).2 (f.range _).1).trans
      ((mul_one _).le.trans (f.range _).2)⟩


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
