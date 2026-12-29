/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoDiagonal

/-! # Representation of each kinetic test martingale by the momentum noise -/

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

/-- The stochastic integral here is realized on the measured path
space by explicit left endpoint sums. The convergence is uniform in
time in mean square and uniform on paths in outer probability. -/
structure ItoRepresentation (y : SI.System W) (i : Fin 4) (P : Measure Book)
    (u : Transition.Jet State) (G : Fin 3 → State → ℝ) : Prop where
  approximants : ∀ n, Martingale (itoSum y i G n) available P ∧
    (∀ v : I, MemLp (itoSum y i G n v) 2 P) ∧
      ∀ᵐ z ∂P, Continuous (fun v => itoSum y i G n v z)
  mean : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ v : I, (∫ z, itoError y i u G n v z ^ 2 ∂P) < ε
  uniform : ∀ ε : ℝ≥0, 0 < ε →
    Tendsto (fun n => P {z | ∃ v, (ε:ℝ) < ‖itoError y i u G n v z‖}) atTop (𝓝 0)

/-- The three continuous Cartesian momentum martingales generate
the stochastic parts of the full kinetic test algebra. -/
structure Represented (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book) : Prop
    extends AngularSystem D y i P where
  represents : ∀ u ∈ tests y i, ∀ G, AngularGradient u G → ItoRepresentation y i P u G

theorem Ledger.represented (p : Ledger D y i univ P Q) (r : KineticBalance D y i R)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) :
    Represented D y i P :=
  ⟨p.angular_system r m b,fun _ j G d =>
    ⟨fun n => ⟨p.ito_martingale d n,p.ito_two m b j d n,p.ito_continuous G n⟩,
      fun _ => p.ito_mean m b j d,fun _ => p.ito_uniform m b j d⟩⟩

/-- For every countable family of specified tests, one deterministic
sequence of refinements works simultaneously on almost every history
for all observation times, including the realized endpoints. -/
theorem Represented.countable (p : Represented D y i P)
    (U : ℕ → Transition.Jet State) (j : ∀ a, U a ∈ tests y i) :
    ∃ (G : ℕ → Fin 3 → State → ℝ) (φ : ℕ → ℕ), (∀ a, AngularGradient (U a) (G a)) ∧
      StrictMono φ ∧ ∀ᵐ z ∂P, ∀ a,
        TendstoUniformly (fun n v => itoSum y i (G a) (φ n) v z)
          (fun v => realCorrected (U a) v z - realCorrected (U a) clockZero z) atTop := by
  choose G d using fun a => angular_gradient (j a)
  obtain ⟨φ,l,h⟩ := diagonal_uniform (H:=fun a => itoError y i (U a) (G a))
    (fun a => (p.represents _ (j a) _ (d a)).uniform)
  refine ⟨G,φ,d,l,?_⟩
  filter_upwards [h] with z k a
  simpa only [Metric.tendstoUniformly_iff,dist_eq_norm,zero_sub,norm_neg,itoError,
    Pi.sub_apply,increment] using k a

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
