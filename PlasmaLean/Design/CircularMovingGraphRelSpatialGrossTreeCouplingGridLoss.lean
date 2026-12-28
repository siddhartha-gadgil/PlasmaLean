/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRemainder

/-! # Trading an endpoint variation estimate for a marked occupation estimate -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {f g h k : State → State → ℝ}
variable {q : Marked → ℝ}
namespace Moment
variable (p : Moment P Q f g)
include p

/-- Endpoint variation is bounded by a fixed integrable density whenever
that density majorizes the generator. -/
theorem endpoint_bound (j : a ≤ b) (e : ∀ x, f x x = 0)
    (m : Integrable q Q) (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z) :
    (∫ z, f (z a) (z b) ∂P) ≤ ∫ z in during (instant a) (instant b), q z ∂Q := by
  rw [p.direct j e]
  exact integral_mono_ae (p.rate_int a).integrableOn m.integrableOn (ae_restrict_of_ae w)

/-- The variation on the marked law costs one *additional* factor of
the mesh width. The time-dependent test controls the previously hidden
phase of each occupation mark. -/
theorem occupation_bound (j : a ≤ b) (e : ∀ x, f x x = 0) (n : ∀ x z, 0 ≤ f x z)
    (h : ∀ᵐ z ∂P, feasible (instant a) (instant b) (z a) (z b))
    (m : Integrable q Q) (s : ∀ᵐ z ∂Q, 0 ≤ q z)
    (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z) :
    (∫ z in during (instant a) (instant b), f (z.1 a) z.2 ∂Q) ≤
      (instant b - instant a) * ∫ z in during (instant a) (instant b), q z ∂Q := by
  let V := during (instant a) (instant b)
  let r : Marked → ℝ := fun z => (instant b - z.2.1) * g (z.1 a) z.2
  let u : Marked → ℝ := fun z => f (z.1 a) z.2
  have t : ∀ᵐ z ∂Q.restrict V, z.2.1 ∈ Ioc (instant a) (instant b) :=
    ae_restrict_mem (measurable_during _ _)
  have d : Integrable r (Q.restrict V) := by
    refine (p.rate_int a).integrableOn.bdd_mul (c:=instant b - instant a)
      (measurable_const.sub (measurable_fst.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [t] with z k
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr k.2)]
    exact sub_le_sub_left k.1.le _
  have v : Integrable u (Q.restrict V) := by
    apply (d.sub (p.remainder_int a (instant b)).integrableOn).congr
    filter_upwards with z
    exact sub_sub_cancel _ _
  have c : 0 ≤ ∫ z in V, (r z - u z) ∂Q := by
    rw [← p.remainder (instant b) j e]
    apply integral_nonneg_of_ae
    filter_upwards [h] with z r
    rcases r.2 with k|k
    · simp [k,e]
    exact mul_nonneg (sub_nonneg.mpr k.2.2) (n _ _)
  rw [integral_sub d v] at c
  apply le_trans (sub_nonneg.mp c)
  rw [← integral_const_mul]
  refine integral_mono_ae d (m.integrableOn.const_mul _) ?_
  filter_upwards [t,ae_restrict_of_ae s,ae_restrict_of_ae w] with z k x y
  exact (mul_le_mul_of_nonneg_left y (sub_nonneg.mpr k.2)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left k.1.le _) x)

end Moment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
