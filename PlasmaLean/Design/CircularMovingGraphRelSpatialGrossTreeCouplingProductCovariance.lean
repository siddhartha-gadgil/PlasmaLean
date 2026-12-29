/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductLift

/-! # Left and right covariance lifts and independence of the product coordinates -/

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

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Covariation.lift_left (p : Covariation (labClock μ) ℱ X Y r)
    (𝒢 : Filtration I mΩ') :
    Covariation (labClock (μ.prod ν)) (jointPast ℱ 𝒢)
      (liftLeft Ω' X) (liftLeft Ω' Y) (fun z => r (z.1.1,z.2)) := by
  refine lab_criterion (p.left.left 𝒢) (p.right.left 𝒢) (time_left p.integrable) ?_
  intro v w h f m
  exact transfer_left ((p.left.change_two v w).integrable_mul (p.right.change_two v w))
    (lab_integrable p.integrable v w) (fun _ e => p.lab h e) m

theorem Covariation.lift_right {C : I → Ω' → ℝ} {g : Ω' × ℝ → ℝ}
    (p : Covariation (labClock ν) 𝒢 B C g) (ℱ : Filtration I mΩ) :
    Covariation (labClock (μ.prod ν)) (jointPast ℱ 𝒢)
      (liftRight Ω B) (liftRight Ω C) (fun z => g (z.1.2,z.2)) := by
  refine lab_criterion (p.left.right ℱ) (p.right.right ℱ) (time_right p.integrable) ?_
  intro v w h f m
  exact transfer_right ((p.left.change_two v w).integrable_mul (p.right.change_two v w))
    (lab_integrable p.integrable v w) (fun _ e => p.lab h e) m

theorem independent_covariance (p : SquareMartingale ℱ μ X) (q : SquareMartingale 𝒢 ν B) :
    Covariation (labClock (μ.prod ν)) (jointPast ℱ 𝒢)
      (liftLeft Ω' X) (liftRight Ω B) 0 := by
  have l := p.left (ν:=ν) 𝒢
  have k := q.right (μ:=μ) ℱ
  refine lab_criterion l k (integrable_zero ..) ?_
  intro v w h f m
  have a := m.integrable ((l.change_two v w).integrable_mul (k.change_two v w))
  apply (integral_prod _ a).trans
  trans ∫ _ : Ω, (0:ℝ) ∂μ
  swap
  · simp
  apply integral_congr_ae
  filter_upwards [m.section_right] with x e
  have d : (∫ y, f (x,y) * (B w y - B v y) ∂ν) = 0 := by
    simp only [mul_sub]
    apply Eq.trans (integral_sub (e.integrable (q.adapted.integrable w))
      (e.integrable (q.adapted.integrable v)))
    exact sub_eq_zero.mpr (q.weighted h e)
  have b : (∫ y, f (x,y) * ((X w x - X v x) * (B w y - B v y)) ∂ν) = 0 := by
    simp_rw [mul_left_comm (f (x,_)) (X w x - X v x)]
    rw [integral_const_mul,d,mul_zero]
  exact b

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
