/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeBox

/-! # Velocity matching and genuine path derivatives at almost every instant -/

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
variable {A : Set ℝ} {U : Set (Space × Mark)}

def KinematicAt (R : Measure (Tree.Path D)) (i : Fin 4) (t : ℝ) :=
  ∀ᵐ u ∂R, u ∈ present birth death t →
    HasDerivAt (walk u) (SI.speed i (momentum i u t)) t

theorem Microscopic.byTime (q : Microscopic D y i h R) :
    ∀ᵐ t ∂period, KinematicAt R i t := by
  let := q.paths.finite
  let G (t : ℝ) (u : Tree.Path D) := u ∈ present birth death t →
    DifferentiableAt ℝ (walk u) t ∧ deriv (walk u) t = SI.speed i (momentum i u t)
  have k : MeasurableSet {z : ℝ × Tree.Path D | G z.1 z.2} := by
    have x : Continuous (Function.uncurry (walk (D:=D))) :=
      eval_cont.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))
    exact MeasurableSet.imp (living_measurable observable.begins observable.ends)
      (((measurableSet_of_differentiableAt_with_param ℝ x).preimage measurable_swap).inter
        (measurableSet_eq_fun observable.joint.snd
          ((SI.speed_smooth i).continuous.measurable.comp q.measurable)))
  have b : ∀ᵐ t ∂period, ∀ᵐ u ∂R, G t u := by
    apply (Measure.ae_ae_comm (p:=G) k).mpr
    filter_upwards [q.kinematics] with u j
    apply ae_restrict_of_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp j] with t l
    exact fun w => ⟨(l w).differentiableAt,(l w).deriv⟩
  filter_upwards [b] with t e
  filter_upwards [e] with u v
  intro l
  rw [← (v l).2]
  exact (v l).1.hasDerivAt

def PhaseAt (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ)
    (R : Measure (Tree.Path D)) (t : ℝ) :=
  ∀ U : Set (Space × Mark), MeasurableSet U →
    R {u | u ∈ present birth death t ∧ atMark i t u ∈ U} =
      ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U)

theorem Microscopic.phaseAt (q : Microscopic D y i h R)
    (k : view R i t = Splice.observed D (cloud y i h) t) : PhaseAt D y i h R t := by
  have w : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i q.smooth q.nonneg
  intro U m
  rw [← view_apply m,k,observed_apply w m]

theorem PhaseAt.velocity (q : PhaseAt D y i h R t) (k : KinematicAt R i t) :
    VelocitySlice D (cloud y i h) t R birth death walk := by
  intro U m
  refine Eq.trans ?_ (q _ (m.preimage physical_meas))
  apply measure_congr
  filter_upwards [k] with u l
  apply and_congr_right
  intro b
  rw [(l b).deriv]
  rfl

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
