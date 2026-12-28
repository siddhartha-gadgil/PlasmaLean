/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingClock

/-! # All conditional occupancy moments are the actual mean elapsed moments -/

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
variable {K L : Kernel State State}

/-- A smooth primitive of one monomial in time. -/
def primitive (n : ℕ) (x : ℝ) := x^(n+1) / ((n:ℝ)+1)

/-- Smoothness of the primitive used in the tensor algebra. -/
theorem primitive_smooth (n : ℕ) : ContDiff ℝ ∞ (primitive n) := by
  unfold primitive
  fun_prop

/-- The primitive normalizes the coefficient of the monomial. -/
theorem primitive_deriv (n : ℕ) (x : ℝ) : deriv (primitive n) x = x^n := by
  have a := ((hasDerivAt_id' x).pow (n+1)).div_const ((n:ℝ)+1)
  rw [show deriv (primitive n) x = _ from a.deriv]
  simp
  field_simp

/-- The occupancy kernel and the mean elapsed interval have the same
nth moment for almost every full input. -/
theorem Conditional.moment (p : Conditional D y i r s K L) (n : ℕ) :
    ∀ᵐ x ∂incoming D y i r s,
      (∫ t, t^n ∂(L x).map Prod.fst) = ∫ t, t^n ∂elapsed r s x.1 (K x) := by
  have := p.endpoint
  have f : Continuous (fun t : ℝ => t^n) := by fun_prop
  filter_upwards [p.support,p.dynkin (time_mem y i (primitive_smooth n))] with x h e
  have b : ∀ᵐ z ∂K x, z.1 ≤ s := h.2.1.mono fun _ w => w.1.1.2
  have u := e.2.2
  simp only [primitive_deriv] at u
  rw [integral_map (f:=fun t : ℝ => t^n) measurable_fst.aemeasurable f.aestronglyMeasurable,
    elapsed_integral h.1.1.1 b f]
  refine Eq.trans u.symm ?_
  have j : Integrable (fun z : State => primitive n z.1) (K x) := e.1
  rw [← show (∫ _ : State, primitive n x.1 ∂K x) = primitive n x.1 from
    by rw [integral_const,probReal_univ,one_smul],← integral_sub j (integrable_const _)]
  apply integral_congr_ae
  filter_upwards [h.2.1] with z k
  rw [← intervalIntegral.integral_of_le k.2.1,integral_pow,sub_div]
  rfl

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
