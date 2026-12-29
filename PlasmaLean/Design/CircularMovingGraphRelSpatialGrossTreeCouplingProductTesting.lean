/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductSections

/-! # A weighted testing criterion for product martingales -/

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
variable {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {𝒢 : Filtration I mΩ'} {B : I → Ω' → ℝ} {r : Ω × ℝ → ℝ}

theorem SquareMartingale.weighted [IsFiniteMeasure μ] (p : SquareMartingale ℱ μ X)
    (e : v ≤ w) (a : Multiplier ℱ μ v f) :
    ∫ z, f z * X w z ∂μ = ∫ z, f z * X v z ∂μ := by
  have h := p.adapted.integrable w
  have g := condExp_mul_of_stronglyMeasurable_left a.adapted (a.integrable h) h
  change (∫ z, (f * X w) z ∂μ) = ∫ z, (f * X v) z ∂μ
  rw [← integral_condExp (f:=f * X w) (ℱ.le v)]
  exact integral_congr_ae (g.trans (EventuallyEq.rfl.mul (p.adapted.condExp_ae_eq e)))

theorem square_criterion [IsFiniteMeasure μ] (h : StronglyAdapted ℱ X)
    (l : ∀ v, MemLp (X v) 2 μ) (c : ∀ᵐ z ∂μ, Continuous (fun v => X v z))
    (m : X clockZero =ᵐ[μ] 0) (d : ∀ v w : I, v ≤ w → ∀ f, Multiplier ℱ μ v f →
      ∫ z, f z * X w z ∂μ = ∫ z, f z * X v z ∂μ) :
    SquareMartingale ℱ μ X := by
  refine ⟨⟨h,?_⟩,l,c,m⟩
  intro v w b
  symm
  have e (s : I) := (l s).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le v) (e w)
    (fun _ _ _ => (e v).integrableOn) _ (h v).aestronglyMeasurable
  intro E a _
  have k : Multiplier ℱ μ v (E.indicator fun _ => 1) := by
    refine ⟨stronglyMeasurable_const.indicator a,1,Eventually.of_forall fun z => ?_⟩
    by_cases r : z ∈ E <;> simp [r]
  have j (t : I) : (∫ z, E.indicator (fun _ => (1:ℝ)) z * X t z ∂μ) = ∫ z in E, X t z ∂μ := by
    rw [← integral_indicator (ℱ.le v E a)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases r : z ∈ E <;> simp [r]
  rw [← j,← j,d v w b _ k]

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
