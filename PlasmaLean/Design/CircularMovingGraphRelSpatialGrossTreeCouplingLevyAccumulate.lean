/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevySquare

/-! # Orthogonality and energy growth of the left-point sums -/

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

variable [IsFiniteMeasure μ]

theorem Law.orthogonal (p : Law μ ℱ X c) (e : v ≤ w)
    (d : StronglyMeasurable[ℱ v] f) (b : MemLp f 2 μ)
    (k : MemLp (weightedChange (X v) X v w) 2 μ) :
    (∫ z, f z * weightedChange (X v) X v w z ∂μ) = 0 := by
  have a := p.process.adapted
  have q : μ[weightedChange (X v) X v w | ℱ v] =ᵐ[μ] 0 := by
    change μ[X v * (X w - X v) | ℱ v] =ᵐ[μ] 0
    apply (condExp_mul_of_stronglyMeasurable_left (a.stronglyAdapted v)
      (k.integrable (by norm_num)) ((a.integrable w).sub (a.integrable v))).trans
    exact (EventuallyEq.rfl.mul (p.process.center e)).trans (by rw [mul_zero])
  have u := condExp_mul_of_stronglyMeasurable_left d (b.integrable_mul k)
    (k.integrable (by norm_num))
  change (∫ z, (f * weightedChange (X v) X v w) z ∂μ) = 0
  rw [← integral_condExp (f:=f * weightedChange (X v) X v w) (ℱ.le v)]
  rw [integral_congr_ae (u.trans (EventuallyEq.rfl.mul q)),mul_zero]
  exact integral_zero ..

def limitCost (μ : Measure Ω) (c : ℝ) := c * (c * 10 * μ.real univ)

theorem Law.grow (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w)
    (d : StronglyMeasurable[ℱ v] f) (b : MemLp f 2 μ) :
    let g := weightedChange (X v) X v w
    MemLp (f+g) 2 μ ∧
    (∫ z, (f z + g z)^2 ∂μ) ≤ (∫ z, f z ^ 2 ∂μ) + limitCost μ c * (w.val-v.val) := by
  let g := weightedChange (X v) X v w
  obtain ⟨k,h⟩ := p.square_weighted a e (p.process.adapted.stronglyAdapted v)
    (p.process.square v)
  have m := p.orthogonal e d b k
  have l : (∫ z, g z ^ 2 ∂μ) ≤ limitCost μ c * (w.val-v.val) := by
    rw [p.energy] at h
    apply le_trans h
    rw [limitCost,show c * (c * 10 * μ.real univ) * (w.val-v.val) =
      c * (w.val-v.val) * (c * 10 * μ.real univ) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left v.property.2 a) measureReal_nonneg)
      (mul_nonneg a (sub_nonneg.mpr e))
  have r : (fun z => (f z + g z)^2) =
      (fun z => f z ^ 2 + 2 * (f z * g z) + g z ^ 2) := by ext; ring
  refine ⟨b.add k,?_⟩
  change (∫ z, (f z + g z)^2 ∂μ) ≤ _
  have u : Integrable (fun z => 2 * (f z * g z)) μ := (b.integrable_mul k).const_mul _
  rw [r,integral_add (b.integrable_sq.fun_add u) k.integrable_sq,
    integral_add b.integrable_sq u,integral_const_mul]
  change (∫ z, f z ^ 2 ∂μ) + 2 * (∫ z, f z * weightedChange (X v) X v w z ∂μ) + _ ≤ _
  rw [m,mul_zero,add_zero]
  exact add_le_add le_rfl l

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
