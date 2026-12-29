/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftCauchy

/-! # Terminal energy controls the path distance between successive integrals -/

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
theorem square_submartingale [IsFiniteMeasure μ] (h : Martingale X ℱ μ)
    (d : ∀ v, MemLp (X v) 2 μ) :
    Submartingale (fun v z => X v z ^ 2) ℱ μ := by
  apply submartingale_of_setIntegral_le (fun v => (h.stronglyAdapted v).pow 2)
    (fun v => (d v).integrable_sq)
  intro v w q U m
  have e := h.setIntegral_sub_sq q (d w) m
  rw [integral_sub (d w).integrable_sq.integrableOn (d v).integrable_sq.integrableOn] at e
  exact sub_nonneg.mp (e ▸ (integral_nonneg fun z => sq_nonneg (X w z - X v z)))

theorem maximal_bound [IsFiniteMeasure μ] (h : Martingale X ℱ μ)
    (d : ∀ v, MemLp (X v) 2 μ) (c : ∀ᵐ z ∂μ, Continuous (fun v => X v z))
    {ε : ℝ≥0} (a : 0 < ε) :
    μ {z | ∃ v, (ε:ℝ) < ‖X v z‖} ≤
      ENNReal.ofReal (∫ z, X clockEnd z ^ 2 ∂μ) / ((ε^2:ℝ≥0) : ℝ≥0∞) := by
  have e : ((ε^2:ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  apply (ENNReal.le_div_iff_mul_le (.inl e) (.inl ENNReal.coe_ne_top)).mpr
  rw [mul_comm]
  have k := (square_submartingale h d).mul_measure_exists_le_lt_le
    (fun v z => sq_nonneg _) (T:=clockEnd)
    (c.mono fun z l v _ => (l.pow 2).continuousWithinAt) (ε^2)
  apply le_trans _ k
  apply mul_le_mul_right
  apply measure_mono
  rintro z ⟨v,g⟩
  refine ⟨v,v.property.2,?_⟩
  simpa [Real.norm_eq_abs] using pow_lt_pow_left₀ g ε.coe_nonneg (show (2:ℕ) ≠ 0 by norm_num)


variable {A : ℕ → I → Ω → ℝ}

theorem CauchySquare.path [IsFiniteMeasure μ] (d : CauchySquare μ A)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) {ε : ℝ≥0} (a : 0 < ε) :
    Tendsto (fun n : ℕ × ℕ => μ {z | ∃ v, (ε:ℝ) < dist (A n.1 v z) (A n.2 v z)})
      atTop (𝓝 0) := by
  unfold CauchySquare at d
  have e : ((ε^2:ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  have g := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal d) (.inr e)
  rw [ENNReal.ofReal_zero,ENNReal.zero_div] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g (fun _ => bot_le)
  intro n
  have r := (p n.1).add (p n.2).neg
  rw [← sub_eq_add_neg] at r
  simpa only [Pi.sub_apply,dist_eq_norm] using maximal_bound r.adapted r.square r.continuous a

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
