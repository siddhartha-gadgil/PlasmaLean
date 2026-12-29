/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftIntegral

/-! # Applying stochastic integration to the live measured histories -/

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
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic
namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- On the measured kinetic histories the relevant time law is the
marked occupation of the particles during their actual lifetimes. -/
def physicalTime : TimeLaw P Marked :=
  ⟨Q,Prod.fst,fun z => z.2.1,measurable_fst,measurable_fst.comp measurable_snd,
    fun {_} h => p.lift h,p.time⟩

theorem angular_martingale (j : Fin 3) :
    SquareMartingale available P (noise y i j) :=
  ⟨p.noise_martingale j,p.noise_square j,p.noise_continuous j,Eventually.of_forall (noise_zero y i j)⟩

theorem angular_bracket (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (j k : Fin 3) :
    Covariation p.physicalTime available (noise y i j) (noise y i k)
      (fun z => diffusion y i j k z.2) := by
  simp only [diffusion_eq b]
  have a := momentum_test y i j
  have d := momentum_test y i k
  refine ⟨p.angular_martingale j,p.angular_martingale k,p.rate_marked a d,?_⟩
  intro v w h f l
  simp only [noise_sub]
  exact p.weighted_moment a d h (show PastWeight P v f from ⟨l.adapted,l.bound⟩)

theorem continuous_weight {g : State → ℝ} (d : Continuous g) :
    Approximation p.physicalTime available
      (fun _ v z => g (travel z v.val)) (fun z => g z.2) := by
  obtain ⟨C,h⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn d.continuousOn
  constructor
  · intro n v
    refine ⟨(d.measurable.comp (travel_adapted v).measurable).stronglyMeasurable,C,?_⟩
    filter_upwards [p.real_support] with z e
    exact h _ (e.1 _ v.property)
  · refine ⟨C,?_⟩
    change ∀ᵐ z ∂Q, ∀ n, ‖g (leftMark n z)‖ ≤ C
    filter_upwards [p.lift p.real_support] with z e n
    exact h _ (e.1 _ (preceding n z.2.1).property)
  exact p.leftMark_limit.mono fun _ k => (d.tendsto _).comp k

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
