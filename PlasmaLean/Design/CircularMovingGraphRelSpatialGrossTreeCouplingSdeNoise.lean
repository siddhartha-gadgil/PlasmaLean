/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeTensor

/-! # The normalized continuous Cartesian momentum martingales -/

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

variable {j k l : Fin 3}


def clockZero : I := ⟨0,le_rfl,by norm_num⟩

def noise (y : SI.System W) (i : Fin 4) (j : Fin 3) (v : I) (z : Book) :=
  realCorrected (momentumJet y i j) v z - realCorrected (momentumJet y i j) clockZero z

theorem noise_zero (y : SI.System W) (i : Fin 4) (j : Fin 3) (z : Book) :
    noise y i j clockZero z = 0 := sub_self _

theorem noise_sub (y : SI.System W) (i : Fin 4) (j : Fin 3) (v w : I) (z : Book) :
    noise y i j w z - noise y i j v z =
      realCorrected (momentumJet y i j) w z - realCorrected (momentumJet y i j) v z :=
  sub_sub_sub_cancel_right ..

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem noise_martingale (j : Fin 3) :
    Martingale (noise y i j) available P := by
  have := p.finite
  have m := p.real_martingale (momentum_test y i j)
  let : OrderBot I := { bot := clockZero, bot_le := fun v => v.property.1 }
  have a : StronglyMeasurable[available ⊥] (realCorrected (momentumJet y i j) clockZero) :=
    m.stronglyAdapted clockZero
  exact m.sub (martingale_const_fun available P a (m.integrable clockZero))

theorem noise_square (j : Fin 3) (v : I) : MemLp (noise y i j v) 2 P :=
  (p.real_two (momentum_test y i j) v).sub (p.real_two (momentum_test y i j) clockZero)

theorem noise_continuous (j : Fin 3) : ∀ᵐ z ∂P, Continuous (fun v => noise y i j v z) := by
  filter_upwards [p.real_value (momentum_test y i j)] with z m
  exact m.2.sub continuous_const

theorem noise_covariance (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j k : Fin 3) (h : v ≤ w) (m : MeasurableSet[available v] V) :
    (∫ z in V, (noise y i j w z - noise y i j v z) *
      (noise y i k w z - noise y i k v z) ∂P) =
      ∫ z in V, along (diffusion y i j k) v.val w.val z ∂P := by
  simp only [noise_sub,diffusion_eq b]
  exact p.covariance_exact (momentum_test y i j) (momentum_test y i k) h m

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
