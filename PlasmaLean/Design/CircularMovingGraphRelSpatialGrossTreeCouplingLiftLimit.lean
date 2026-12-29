/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftComplete

/-! # Continuous martingale realization of the terminal Cauchy limit -/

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

variable {A : ℕ → I → Ω → ℝ}

theorem MeanLimit.martingale [IsFiniteMeasure μ] (l : MeanLimit μ A X)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) (a : StronglyAdapted ℱ X) :
    Martingale X ℱ μ := by
  refine ⟨a,?_⟩
  intro v w h
  symm
  have f (u : I) := (l.square u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le v) (f w)
    (fun _ _ _ => (f v).integrableOn) _ (a v).aestronglyMeasurable
  intro E m _
  have b := ℱ.le v E m
  exact tendsto_nhds_unique (l.event p b v) ((l.event p b w).congr'
    (Eventually.of_forall fun n => ((p n).adapted.setIntegral_eq h m).symm))

theorem CauchySquare.complete [IsFiniteMeasure μ] (d : CauchySquare μ A)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) :
    ∃ X, SquareMartingale ℱ μ X ∧ MeanLimit μ A X ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ,
        TendstoUniformly (fun n v => A (φ n) v z) (fun v => X v z) atTop := by
  obtain ⟨X,φ,l,a,h⟩ := d.realization p
  have t := d.mean p l a (h.mono fun _ e v => e.2.tendsto_at v)
  refine ⟨X,⟨t.martingale p a,t.square,h.mono fun _ e => e.1,?_⟩,t,φ,l,h.mono fun _ e => e.2⟩
  filter_upwards [h,ae_all_iff.mpr fun n => (p n).initial] with z k b
  have e := k.2.tendsto_at clockZero
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (b (φ n)).symm))

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
