/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovPolar

/-! # Every pair of kinetic tests has the exact continuous covariance compensator -/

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
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The compensated product is a martingale in the full filtration. -/
theorem covariance_martingale (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    Martingale (continuousCov y i u u') available P :=
  (((p.continuous_square ((tests y i).add_mem j k)).sub
    (p.continuous_square j)).sub (p.continuous_square k)).smul (1/2:ℝ)

/-- The covariance compensator is given by the time integral of
twice the carré du champ along the actual lived segment. -/
theorem covariance_value (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    ∀ᵐ z ∂P, (∀ v : I, continuousCov y i u u' v z =
        realCorrected u v z * realCorrected u' v z - along (rateCov y i u u') 0 v.val z) ∧
      Continuous (fun v : I => continuousCov y i u u' v z) := by
  filter_upwards [(p.paid_match ((tests y i).add_mem j k)).value,(p.paid_match j).value,
    (p.paid_match k).value,p.real_value j,p.real_value k,p.rate_sum j k,p.corrected_sum j k]
    with z a b c d e f g
  constructor
  · intro v
    simp only [continuousCov,continuousSquare,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      a.1,b.1,c.1,d.1,e.1,paidAt,f,g]
    ring
  exact continuous_const.mul ((a.2.sub b.2).sub c.2)

theorem propagated_variance (j : u ∈ tests y i) (h : v ≤ w) (m : MeasurableSet[available v] V) :
    (∫ z in V, (realCorrected u w z - realCorrected u v z)^2 ∂P) =
      ∫ z in V, along (rateCov y i u u) v.val w.val z ∂P := by
  have := p.finite
  have l := p.rate_regular j j
  have e (s : I) : (∫ z in V, continuousSquare y i u s z ∂P) =
      (∫ z in V, realCorrected u s z^2 ∂P) - ∫ z in V, along (rateCov y i u u) 0 s.val z ∂P := by
    rw [← integral_sub (p.real_two j s).integrable_sq.integrableOn
      (p.along_int l.1 l.2 0 s.val).integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (p.paid_match j).value,ae_restrict_of_ae (p.real_value j)]
      with z a b
    rw [continuousSquare,a.1,b.1]
    rfl
  have r := (p.continuous_square j).setIntegral_eq h m
  have q : along (rateCov y i u u) 0 w.val =ᵐ[P]
      fun z => along (rateCov y i u u) 0 v.val z + along (rateCov y i u u) v.val w.val z :=
    (p.path_int l.1 l.2).1.mono fun _ d => along_add d v.property.1 h
  rw [e v,e w,integral_congr_ae (ae_restrict_of_ae q),
    integral_add (p.along_int l.1 l.2 0 v.val).integrableOn
      (p.along_int l.1 l.2 v.val w.val).integrableOn] at r
  rw [(p.real_martingale j).setIntegral_sub_sq h (p.real_two j w) m,
    integral_sub (p.real_two j w).integrable_sq.integrableOn (p.real_two j v).integrable_sq.integrableOn]
  linarith only [r]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
