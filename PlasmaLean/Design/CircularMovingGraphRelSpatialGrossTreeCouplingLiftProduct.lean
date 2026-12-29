/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftLimit

/-! # Transfer of conditional increment products through Hilbert space limits -/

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

theorem MeanLimit.products [IsFiniteMeasure μ] (l : MeanLimit μ A X)
    (p : ∀ n, SquareMartingale ℱ μ (A n))
    (q : SquareMartingale ℱ μ Y) (d : Multiplier ℱ μ v f) (w : I) :
    Tendsto (fun n => ∫ z, f z * ((A n w z - A n v z) * (Y w z - Y v z)) ∂μ)
      atTop (𝓝 (∫ z, f z * ((X w z - X v z) * (Y w z - Y v z)) ∂μ)) := by
  have h := d.two (q.change_two v w)
  have e (M : I → Ω → ℝ) (m : ∀ v, MemLp (M v) 2 μ) :
      (∫ z, M w z * (f * (Y w - Y v)) z ∂μ) - (∫ z, M v z * (f * (Y w - Y v)) z ∂μ) =
      ∫ z, f z * ((M w z - M v z) * (Y w z - Y v z)) ∂μ := by
    apply Eq.trans (integral_sub ((m w).integrable_mul h) ((m v).integrable_mul h)).symm
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.mul_apply,Pi.sub_apply]
    ring
  have a := (l.pair p h w).sub (l.pair p h v)
  rw [e _ l.square] at a
  exact a.congr' (Eventually.of_forall fun n => e _ (p n).square)

variable {F : ℕ → I → Ω → ℝ} {r : Z → ℝ}

theorem Approximation.dominated (d : Approximation ρ ℱ F r) (k : Integrable g ρ.law)
    (b : ∀ n, Integrable (ρ.leftValue (F n) n * g) ρ.law) :
    Integrable (r*g) ρ.law ∧ ∀ E : Set Z,
      Tendsto (fun n => ∫ z in E, (ρ.leftValue (F n) n * g) z ∂ρ.law)
        atTop (𝓝 (∫ z in E, (r*g) z ∂ρ.law)) := by
  obtain ⟨C,e⟩ := d.bounded
  have a (n : ℕ) := (b n).aestronglyMeasurable
  have l : ∀ᵐ z ∂ρ.law, Tendsto (fun n => (ρ.leftValue (F n) n * g) z) atTop (𝓝 ((r*g) z)) :=
    d.limit.mono fun z p => p.mul_const (g z)
  have m (n : ℕ) : ∀ᵐ z ∂ρ.law, ‖(ρ.leftValue (F n) n * g) z‖ ≤ C * ‖g z‖ :=
    e.mono fun z h => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
  constructor
  · apply (k.norm.const_mul C).mono' (aestronglyMeasurable_of_tendsto_ae atTop a l)
    filter_upwards [l,ae_all_iff.mpr m] with z t h
    exact le_of_tendsto t.norm (Eventually.of_forall h)
  intro E
  exact tendsto_integral_of_dominated_convergence _ (fun n => (a n).restrict)
    (k.norm.const_mul C).integrableOn (fun n => ae_restrict_of_ae (m n)) (ae_restrict_of_ae l)

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
