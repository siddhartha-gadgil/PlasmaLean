/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingBox

/-! # Signed phase births, removals and occupation with the measured SI densities -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

def plasma (y : SI.System W) (i : Fin 4) (z : State) :=
  density y i 1 z.1 z.2

def signed (y : SI.System W) (i : Fin 4) (z : State) :=
  (y.u i).S z.1 z.2.1 z.2.2

def weight (μ : Measure State) (g : State → ℝ) : Measure State :=
  μ.withDensity (fun z => ENNReal.ofReal (g z))

def sample (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) : Measure State :=
  (phaseStock D y i 1 t).map (Prod.mk t)

def incoming (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ) : Measure State :=
  sample D y i r + weight (box D y i r s) (signed y i)

def outgoing (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ) : Measure State :=
  sample D y i s + weight (box D y i r s) (-signed y i)

def occupied (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ) : Measure State :=
  weight (box D y i r s) (plasma y i)

theorem signed_meas (y : SI.System W) (i : Fin 4) : Measurable (signed y i) :=
  (y.u i).source.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

theorem plasma_meas (y : SI.System W) (i : Fin 4) : Measurable (plasma y i) :=
  ((y.u i).parts (h:=1) contDiff_const).meas.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

theorem plasma_nonneg (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    ∀ᵐ z ∂box D y i r s, 0 ≤ plasma y i z := by
  have := phase_finite d y i
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (plasma_meas y i))).mpr
  exact ae_of_all _ fun t => density_nonneg _ _ _ contDiff_const (fun _ => zero_le_one) t

theorem signed_int (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    Integrable (signed y i) (box D y i r s) := by
  have h : Continuous (scalar (1 : Space → ℝ)) :=
    (continuous_const (y:= (1:ℝ))).smul continuous_const
  refine (box_major d (source_major y i (ψ:=1) continuous_const) h r s).congr ?_
  filter_upwards with z
  change 1 * (1 * signed y i z) = _
  ring

theorem plasma_int (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    Integrable (plasma y i) (box D y i r s) := by
  have h : Continuous (scalar (1 : Space → ℝ)) :=
    (continuous_const (y:= (1:ℝ))).smul continuous_const
  refine (box_major d ((y.u i).parts (h:=1) contDiff_const) h r s).congr ?_
  filter_upwards with z
  exact one_mul _

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
