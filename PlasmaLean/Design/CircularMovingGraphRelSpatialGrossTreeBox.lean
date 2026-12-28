/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeView

/-! # Reading time rectangles from both sides of the phase law -/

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

abbrev period := volume.restrict (Ioc (0 : ℝ) 10)

theorem view_box [IsFiniteMeasure R] (m : MeasurableSet A) (b : MeasurableSet U) :
    (alive R).map (marked i) (boxAt A U) = ∫⁻ t in A, view R i t U ∂period := by
  have l := living_measurable (observable (D:=D)).begins observable.ends
  have e := (boxAt_meas m b).preimage (marked_meas (D:=D) i)
  rw [Measure.map_apply (marked_meas _) (boxAt_meas m b),alive,Action.population,
    Measure.restrict_apply e,Current.slab,Measure.prod_apply (e.inter l),
    ← lintegral_indicator m]
  apply lintegral_congr
  intro t
  by_cases k : t ∈ A
  · rw [indicator_of_mem k,view_apply b]
    congr 1
    ext u
    exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨k,z.2⟩,z.1⟩⟩
  have q : Prod.mk t ⁻¹' (marked i ⁻¹' boxAt A U ∩ living birth death) =
      (∅ : Set (Tree.Path D)) := eq_empty_of_forall_notMem fun _ z => k z.1.1
  rw [indicator_of_notMem k,q,measure_empty]

theorem observed_box (s : ContDiff ℝ ∞ h) (k : ∀ p, 0 ≤ h p) (m : MeasurableSet A)
    (b : MeasurableSet U) :
    phaseLaw D (cloud y i h) (boxAt A U) =
      ∫⁻ t in A, Splice.observed D (cloud y i h) t U ∂period := by
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i s k
  rw [phase_apply (boxAt_meas m b) s k,Clock.slab,
    lintegral_prod _ (q.joint _ (boxAt_meas m b)).aemeasurable,← lintegral_indicator m]
  apply lintegral_congr
  intro t
  by_cases v : t ∈ A
  · rw [indicator_of_mem v,observed_apply q b]
    apply lintegral_congr
    intro x
    have w : Prod.mk (t,x) ⁻¹' boxAt A U = Prod.mk x ⁻¹' U := by
      ext z
      exact ⟨fun l => l.2,fun l => ⟨v,l⟩⟩
    rw [w]
  rw [indicator_of_notMem v]
  refine Eq.trans ?_ (lintegral_zero (μ:=volume.restrict D))
  apply lintegral_congr
  intro x
  have w : Prod.mk (t,x) ⁻¹' boxAt A U = ∅ :=
    eq_empty_of_forall_notMem fun _ z => v z.1
  rw [w,measure_empty]

theorem Microscopic.snapshot (q : Microscopic D y i h R) :
    ∀ᵐ t ∂period, view R i t = Splice.observed D (cloud y i h) t := by
  let := q.paths.finite
  have w : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i q.smooth q.nonneg
  apply ae_measures
  intro U m
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (view_meas m) (observed_meas w m)
  intro A b _
  rw [← view_box b m,← observed_box q.smooth q.nonneg b m,q.marked]

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
