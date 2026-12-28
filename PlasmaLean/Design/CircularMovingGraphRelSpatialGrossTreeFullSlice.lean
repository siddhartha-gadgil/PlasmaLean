/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeClosedTest

/-! # Exact carried phase marginals at every time including both ends -/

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

def forget (z : Space × Mark) : PairSpace := (z.1,z.2.2)
def restore (i : Fin 4) (z : PairSpace) : Space × Mark := (z.1,i,z.2)

theorem forget_meas : Measurable forget := measurable_fst.prodMk measurable_snd.snd
theorem restore_meas (i : Fin 4) : Measurable (restore i) :=
  measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

theorem restore_frame (R : Measure (Tree.Path D)) (i : Fin 4) (t : ℝ) :
    ((frame R i t).map forget).map (restore i) = frame R i t := by
  rw [frame,Measure.map_map forget_meas (jointPoint_meas _ _ _),
    Measure.map_map (restore_meas i) (forget_meas.comp (jointPoint_meas _ _ _))]
  rfl

theorem restore_observed (p : Microscopic D y i h R) (t : ℝ) :
    ((Splice.observed D (cloud y i h) t).map forget).map (restore i) =
      Splice.observed D (cloud y i h) t := by
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i p.smooth p.nonneg
  ext U m
  rw [Measure.map_apply (restore_meas i) m,
    Measure.map_apply forget_meas (m.preimage (restore_meas i)),
    observed_apply q ((m.preimage (restore_meas i)).preimage forget_meas),observed_apply q m]
  apply lintegral_congr
  intro x
  simp only [cloud,tagged]
  rw [Measure.map_apply measurable_prodMk_left
      (((m.preimage (restore_meas i)).preimage forget_meas).preimage measurable_prodMk_left),
    Measure.map_apply measurable_prodMk_left (m.preimage measurable_prodMk_left)]
  rfl

theorem RegularPaths.all_slices (p : RegularPaths D y i h R) (l : Enclosed D y i)
    (k : t ∈ I) : Slice D y i h R t := by
  have := p.paths.finite
  have := p.finite_observed k
  have z : (frame R i t).map forget = (Splice.observed D (cloud y i h) t).map forget := by
    apply pair_ext
    intro φ ψ f g
    have u : Continuous (pairRead φ ψ) :=
      (f.smooth.continuous.comp continuous_fst).mul
        (g.smooth.continuous.comp continuous_snd)
    rw [integral_map forget_meas.aemeasurable u.aestronglyMeasurable,
      integral_map forget_meas.aemeasurable u.aestronglyMeasurable]
    exact p.product l f g k
  apply p.slice_iff.mpr
  rw [← restore_frame R i t,z,restore_observed p.toMicroscopic t]


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
