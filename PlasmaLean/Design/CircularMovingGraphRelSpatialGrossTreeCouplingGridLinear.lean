/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMoment

/-! # Continuous weights of an earlier observation in a kinetic moment -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Continuity at the sampled phase suffices for the multiplier. It is
automatically bounded on the physical support. -/
theorem linear (h : a ≤ b) (g : u ∈ tests y i) {v : State → ℝ} (c : Continuous v) :
    (∫ z, v (z a) * u.1 (z b) ∂P) - (∫ z, v (z a) * u.1 (z a) ∂P) =
      ∫ z in during (instant a) (instant b), v (z.1 a) * u.2.1 z.2 ∂Q := by
  let A := chamber D y i 0 10
  have k : IsCompact A := compact p.regular y i 0 10
  obtain ⟨C,r⟩ := k.exists_bound_of_continuousOn c.continuousOn
  let w : Book → ℝ := fun z => A.indicator v (z a)
  have m : Measurable w := (c.measurable.indicator k.measurableSet).comp (measurable_pi_apply a)
  have l (z : Book) : ‖w z‖ ≤ max C 0 := by
    by_cases j : z a ∈ A
    · rw [show w z = v (z a) from indicator_of_mem j _]
      exact (r _ j).trans (le_max_left _ _)
    simp [w,j]
  have d : ∀ᵐ z ∂P, w (through a z) = v (z a) := by
    filter_upwards [p.inside] with z e
    change A.indicator v (z (min a a)) = _
    rw [min_self]
    exact indicator_of_mem (e a) _
  have e (j : Stamp) : (fun z => w (through a z) * u.1 (z j)) =ᵐ[P]
      fun z => v (z a) * u.1 (z j) := d.mono fun _ q => congrArg (· * _) q
  have f : (fun z : Marked => w (through a z.1) * u.2.1 z.2) =ᵐ[Q.restrict
      (during (instant a) (instant b))] fun z => v (z.1 a) * u.2.1 z.2 :=
    ae_restrict_of_ae ((p.lift d).mono fun _ q => congrArg (· * _) q)
  rw [← integral_congr_ae (e b),← integral_congr_ae (e a),← integral_congr_ae f]
  exact p.conditioned h g m l

omit p in
/-- A time-weighted jet remains a test, with the exact Leibniz rule. -/
theorem timed (g : u ∈ tests y i) (c : ContDiff ℝ ∞ α) :
    (fun z => α z.1 * u.1 z,fun z => α z.1 * u.2.1 z + deriv α z.1 * u.1 z,
      fun z j => α z.1 * u.2.2 z j) ∈ tests y i := by
  have e := (closed y i).mul _ (time_mem y i c) _ g
  convert e using 1
  ext z j <;> simp [Transition.Jet.product,Transition.Jet.bracket,mul_comm]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
