/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyRemainder

/-! # Bounded complex multipliers at the left endpoint -/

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
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

structure Weight (ℱ : Filtration I mΩ) (v : I) (H : Ω → ℂ) : Prop where
  meas : Measurable[ℱ v] H
  bound : ∀ z, ‖H z‖ ≤ 1

variable {H G : Ω → ℂ}

theorem Weight.re (d : Weight ℱ v H) (μ : Measure Ω) :
    Multiplier ℱ μ v (fun z => (H z).re) := by
  refine ⟨(Complex.measurable_re.comp d.meas).stronglyMeasurable,1,?_⟩
  exact Eventually.of_forall fun z => (Complex.abs_re_le_norm _).trans (d.bound z)

theorem Weight.im (d : Weight ℱ v H) (μ : Measure Ω) :
    Multiplier ℱ μ v (fun z => (H z).im) := by
  refine ⟨(Complex.measurable_im.comp d.meas).stronglyMeasurable,1,?_⟩
  exact Eventually.of_forall fun z => (Complex.abs_im_le_norm _).trans (d.bound z)

theorem Weight.bdd (d : Weight ℱ v H) (u : Integrable G μ) :
    Integrable (fun z => H z * G z) μ :=
  u.bdd_mul (d.meas.mono (ℱ.le v) le_rfl).aestronglyMeasurable (Eventually.of_forall d.bound)

variable [IsFiniteMeasure μ]

theorem Weight.integrable (d : Weight ℱ v H) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable H μ :=
  (MemLp.of_bound (p:=1) (d.meas.mono (ℱ.le v) le_rfl).aestronglyMeasurable 1
    (Eventually.of_forall d.bound)).integrable le_rfl

theorem Weight.moment (d : Weight ℱ v H) (u : Integrable f μ) (r : ℝ)
    (m : ∀ h, Multiplier ℱ μ v h →
      (∫ z, h z * f z ∂μ) = r * ∫ z, h z ∂μ) :
    (∫ z, H z * (f z : ℂ) ∂μ) = (r:ℂ) * (∫ z, H z ∂μ) := by
  have k : Integrable (fun z => H z * (f z : ℂ)) μ := d.bdd (u.ofReal (𝕜:=ℂ))
  apply Complex.ext
  · change RCLike.re (_:ℂ) = _
    rw [←integral_re k,Complex.mul_re]
    change (∫ z, (H z * (f z:ℂ)).re ∂μ) = _ * RCLike.re (_:ℂ) - _
    rw [←integral_re (d.integrable μ)]
    simpa [Complex.mul_re] using m _ (d.re μ)
  change RCLike.im (_:ℂ) = _
  rw [←integral_im k,Complex.mul_im]
  change (∫ z, (H z * (f z:ℂ)).im ∂μ) = _ * RCLike.im (_:ℂ) + _
  rw [←integral_im (d.integrable μ)]
  simpa [Complex.mul_im] using m _ (d.im μ)

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
