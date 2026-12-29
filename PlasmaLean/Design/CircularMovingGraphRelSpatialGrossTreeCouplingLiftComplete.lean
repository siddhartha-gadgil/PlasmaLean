/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftPairing

/-! # Completion of the uniform path limit in L² at every time -/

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

variable {A : ℕ → I → Ω → ℝ} {φ : ℕ → ℕ}

theorem CauchySquare.mean [IsFiniteMeasure μ] (d : CauchySquare μ A)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) (s : StrictMono φ)
    (a : StronglyAdapted ℱ X)
    (l : ∀ᵐ z ∂μ, ∀ v, Tendsto (fun n => A (φ n) v z) atTop (𝓝 (X v z))) :
    MeanLimit μ A X := by
  have q (v : I) : MemLp (X v) 2 μ := by
    obtain ⟨n,e⟩ := (d.fatou p s l zero_lt_one).exists
    have m := ((p n).adapted.stronglyAdapted v).sub (a v)
    have h : MemLp (A n v - X v) 2 μ :=
      (memLp_two_iff_integrable_sq (m.mono (ℱ.le v)).aestronglyMeasurable).mpr (e v).1
    simpa only [sub_sub_cancel] using ((p n).square v).sub h
  refine ⟨q,?_⟩
  intro v h
  apply Metric.tendsto_nhds.mpr
  intro ε a
  have g : 0 < ε ^ 2 / 2 := by positivity
  filter_upwards [d.fatou p s l g] with n e
  apply (sq_lt_sq₀ dist_nonneg a.le).mp
  rw [distance_square]
  exact lt_of_le_of_lt (e v).2 (by linarith only [g])

theorem MeanLimit.event [IsFiniteMeasure μ] (l : MeanLimit μ A X)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) (h : MeasurableSet E) (v : I) :
    Tendsto (fun n => ∫ z in E, A n v z ∂μ) atTop (𝓝 (∫ z in E, X v z ∂μ)) := by
  have k := l.pair p ((memLp_const (μ:=μ) (p:=2) (1:ℝ)).indicator h.nullMeasurableSet) v
  have e (F : Ω → ℝ) : (∫ z, F z * E.indicator (fun _ => (1:ℝ)) z ∂μ) =
      ∫ z in E, F z ∂μ := by
    rw [← integral_indicator h]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases a : z ∈ E <;> simp [a]
  simpa only [e] using k

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
