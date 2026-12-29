/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductCovariance
public import TauCeti.Probability.BrownianMotion.WienerMeasure

public import TauCeti.Probability.BrownianMotion.Martingale

/-! # Tau Ceti Wiener measure on the finite laboratory clock -/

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

abbrev WienerPath := C(ℝ≥0,ℝ)
abbrev WienerLaw := TauCeti.wienerMeasure

def evaluation (t : ℝ≥0) (x : WienerPath) := x t

theorem evaluation_meas (t : ℝ≥0) : StronglyMeasurable (evaluation t) :=
  (continuous_eval_const (F:=WienerPath) t).stronglyMeasurable

def naturalPast := Filtration.natural evaluation evaluation_meas

theorem canonical : TauCeti.Probability.IsFilteredPreBrownianReal
    naturalPast evaluation WienerLaw :=
  TauCeti.isBrownianReal_eval_wienerMeasure.isFilteredPreBrownianReal_natural evaluation_meas

def labIndex (v : I) : ℝ≥0 := ⟨v.val,v.property.1⟩

theorem labIndex_mono : Monotone labIndex := fun _ _ h => h

def wienerPast := naturalPast.comp labIndex_mono

def wienerValue (v : I) := evaluation (labIndex v)

theorem wiener_martingale :
    SquareMartingale wienerPast WienerLaw wienerValue := by
  refine ⟨canonical.martingale.comp labIndex_mono,fun _ =>
    canonical.memLp_eval _ (by norm_num),?_,canonical.eval_zero_ae_eq_zero⟩
  exact Eventually.of_forall fun z =>
    z.continuous.comp (show Continuous labIndex from
      NNReal.isEmbedding_coe.continuous_iff.mpr continuous_subtypeVal)

theorem wiener_variance (a : v ≤ w) :
    WienerLaw[fun z => (wienerValue w z - wienerValue v z)^2 | wienerPast v] =ᵐ[WienerLaw]
      fun _ => w.val - v.val := by
  have m : ∀ v : I, ((labIndex v : ℝ≥0) : ℝ) = v.val := fun _ => rfl
  have b := canonical.condExp_sub_sq (labIndex_mono a)
  rw [m,m] at b
  simp only [wienerPast,Filtration.comp_apply,wienerValue]
  exact b

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
