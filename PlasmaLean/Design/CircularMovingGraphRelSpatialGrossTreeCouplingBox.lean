/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingTime

/-! # Integrability of phase-space generators on arbitrary pulse intervals -/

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

def box (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ) : Measure State :=
  (volume.restrict (Ioc r s)).prod (phaseBox D y i)

theorem phase_finite (d : Regular D) (y : SI.System W) (i : Fin 4) :
    IsFiniteMeasure (phaseBox D y i) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact d.bd.measure_lt_top⟩
  unfold phaseBox
  infer_instance

theorem box_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    IsFiniteMeasure (box D y i r s) := by
  have := phase_finite d y i
  unfold box
  infer_instance

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {f : PhaseMoment.Field G} {A : Space → G →L[ℝ] ℝ}

omit [CompleteSpace G] in
theorem box_major (d : Regular D) (m : Major (y.u i).R f) (c : Continuous A) (r s : ℝ) :
    Integrable (fun z : State => A z.2.1 (f z.1 z.2.1 z.2.2)) (box D y i r s) := by
  have := phase_finite d y i
  obtain ⟨b,k,u⟩ := m.bound
  let g := k.aemeasurable.mk b
  have h : Measurable g := k.aemeasurable.measurable_mk
  have w : Integrable g (cap (y.u i).R) := k.congr k.aemeasurable.ae_eq_mk
  have a : IntegrableOn (fun x => ‖A x‖) D :=
    (c.norm.continuousOn.integrableOn_compact d.bd.isCompact_closure).mono_set subset_closure
  have j := (a.mul_prod w).comp_snd (volume.restrict (Ioc r s))
  have l : Measurable (fun z : State => f z.1 z.2.1 z.2.2) :=
    m.meas.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have b₀ : ∀ᵐ z ∂box D y i r s, ‖f z.1 z.2.1 z.2.2‖ ≤ g z.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le l.norm (h.comp (measurable_snd.comp measurable_snd)))).mpr ?_
    filter_upwards with t
    have d : Measurable (fun z : PairSpace => f t z.1 z.2) := l.comp measurable_prodMk_left
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le d.norm (h.comp measurable_snd))).mpr ?_
    filter_upwards with x
    filter_upwards [u t x,k.aemeasurable.ae_eq_mk] with p h₁ h₂
    exact h₁.trans h₂.le
  refine j.mono' (by fun_prop) ?_
  filter_upwards [b₀] with z e
  exact ((A z.2.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
