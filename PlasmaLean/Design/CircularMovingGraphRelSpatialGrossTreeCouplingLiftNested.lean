/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftLinear

/-! # Covariance on nested time windows -/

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

theorem SquareMartingale.center [IsFiniteMeasure μ] (p : SquareMartingale ℱ μ X)
    (a : v ≤ w) :
    μ[X w - X v | ℱ v] =ᵐ[μ] 0 := by
  have h := p.adapted
  apply (condExp_sub (h.integrable w) (h.integrable v) (ℱ v)).trans
  rw [condExp_of_stronglyMeasurable (ℱ.le v) (h.stronglyAdapted v) (h.integrable v)]
  exact ((h.condExp_ae_eq a).sub EventuallyEq.rfl).trans (by rw [sub_self])

def cross (f : Ω → ℝ) (X Y : I → Ω → ℝ) (s t v w : I) (z : Ω) :=
  f z * ((X t z - X s z) * (Y w z - Y v z))

theorem SquareMartingale.cross_zero [IsFiniteMeasure μ] (p : SquareMartingale ℱ μ X)
    (q : SquareMartingale ℱ μ Y) (a : v ≤ w) (b : w ≤ s) (c : s ≤ t)
    (h : Multiplier ℱ μ s f) :
    (∫ z, cross f X Y s t v w z ∂μ) = 0 := by
  have m : StronglyMeasurable[ℱ s] (f * (Y w - Y v)) :=
    h.adapted.mul (((q.adapted.stronglyAdapted w).mono (ℱ.mono b)).sub
      ((q.adapted.stronglyAdapted v).mono (ℱ.mono (a.trans b))))
  have k := p.change_two s t
  have r := condExp_mul_of_stronglyMeasurable_left m
    ((h.two (q.change_two v w)).integrable_mul k) (k.integrable (by norm_num))
  have e : cross f X Y s t v w = (f * (Y w - Y v)) * (X t - X s) := by
    ext z
    simp only [cross,Pi.mul_apply,Pi.sub_apply]
    ring
  rw [e,← integral_condExp (f:=(f * (Y w - Y v)) * (X t - X s)) (ℱ.le s)]
  rw [integral_congr_ae (r.trans (EventuallyEq.rfl.mul (p.center c))),mul_zero]
  exact integral_zero ..

theorem Covariation.nested [IsFiniteMeasure μ] (p : Covariation ρ ℱ X Y g)
    (a : v ≤ s) (b : s ≤ t) (c : t ≤ w) (h : Multiplier ℱ μ s f) :
    (∫ z, cross f X Y s t v w z ∂μ) =
      ∫ z in ρ.span s t, f (ρ.base z) * g z ∂ρ.law := by
  have u := p.left.change_two s t
  have i (v w : I) : Integrable (cross f X Y s t v w) μ :=
    h.integrable (u.integrable_mul (p.right.change_two v w))
  have l := p.left.cross_zero p.right a le_rfl b h
  have r := p.right.cross_zero p.left b le_rfl c (h.later b)
  have j : Integrable (cross f Y X t w s t) μ :=
    h.integrable ((p.right.change_two t w).integrable_mul u)
  have e : cross f X Y s t v w = fun z =>
      cross f X Y s t v s z + cross f X Y s t s t z + cross f Y X t w s t z := by
    ext z
    unfold cross
    ring
  rw [e,integral_add ((i v s).fun_add (i s t)) j,integral_add (i v s) (i s t),
    l,r,zero_add,add_zero]
  exact p.increments _ _ b _ h

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
