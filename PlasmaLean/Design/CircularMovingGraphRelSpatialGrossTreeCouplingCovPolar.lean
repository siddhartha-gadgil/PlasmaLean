/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovContinuous

/-! # Polarization at the process level with continuous compensation -/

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

theorem rateCov_add (y : SI.System W) (i : Fin 4) (u v : Transition.Jet State)
    (x : State) :
    rateCov y i (u+v) (u+v) x =
      rateCov y i u u x + rateCov y i v v x + 2 * rateCov y i u v x := by
  simp only [rateCov,Transition.Jet.bracket,Prod.snd_add,Pi.add_apply,Fin.sum_univ_three]
  ring

/-- Polarization preserves adaptedness everywhere, including on
exceptional trajectories where the integral is only a total definition. -/
def continuousCov (y : SI.System W) (i : Fin 4) (u v : Transition.Jet State) :=
  (1/2:ℝ) • (continuousSquare y i (u+v) - continuousSquare y i u - continuousSquare y i v)

theorem integral_add_twice {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} (a : Integrable f μ) (b : Integrable g μ) (c : Integrable h μ) :
    (∫ x, f x + g x + 2 * h x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + 2 * ∫ x, h x ∂μ := by
  have e : Integrable (fun x => f x + g x) μ := a.add b
  have l : Integrable (fun x => 2 * h x) μ := c.const_mul 2
  rw [integral_add e l,integral_add a b,integral_const_mul]

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem along_integrable (m : Measurable g) (l : Integrable g (occupied D y i 0 10)) :
    ∀ᵐ z ∂P, ∀ r s : ℝ, IntegrableOn (fun t => g (travel z t)) (Ioc r s ∩ lived z) := by
  filter_upwards [(p.path_int m l).1] with z e
  exact fun _ _ => e.mono_set inter_subset_right

theorem rate_sum (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    ∀ᵐ z ∂P, ∀ r s : ℝ, along (rateCov y i (u+u') (u+u')) r s z =
      along (rateCov y i u u) r s z + along (rateCov y i u' u') r s z +
        2 * along (rateCov y i u u') r s z := by
  have q := p.rate_regular j j
  have w := p.rate_regular k k
  have e := p.rate_regular j k
  filter_upwards [p.along_integrable q.1 q.2,p.along_integrable w.1 w.2,
    p.along_integrable e.1 e.2] with z a b c
  intro r s
  simp only [along,rateCov_add]
  exact integral_add_twice (a r s) (b r s) (c r s)

theorem corrected_sum (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    ∀ᵐ z ∂P, ∀ t : ℝ, compensatedAt (u+u') t z =
      compensatedAt u t z + compensatedAt u' t z := by
  have q := (p.regularity j).2
  have w := (p.regularity k).2
  filter_upwards [p.along_integrable q.1 q.2,p.along_integrable w.1 w.2] with z a b
  intro t
  simp only [compensatedAt,Prod.fst_add,Prod.snd_add,Pi.add_apply,along]
  rw [integral_add (a 0 t) (b 0 t)]
  ring

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
