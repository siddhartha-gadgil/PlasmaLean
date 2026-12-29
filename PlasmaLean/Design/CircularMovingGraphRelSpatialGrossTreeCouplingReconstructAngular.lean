/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructDominated

/-! # Recovering the measured momentum noise from its normalized angular drivers -/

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

variable {p : Ledger D y i univ P Q} {T : Fin 3 → I → Book → ℝ}

namespace TangentialDriver

theorem positive (d : TangentialDriver p κ T) (q : Space) : 0 ≤ y.ν i ‖q‖ := by
  rw [d.rate]
  exact div_nonneg d.nonnegative (by positivity)

theorem matrix (d : TangentialDriver p κ T) (j : Fin 3) :
    MatrixLaw p.physicalTime available (noise y i j) T (sigmaRow y i j) (tangentMatrix κ) := by
  refine ⟨(p.angular_bracket d.positive j j).congr ?_,fun k => d.mixed k j,d.tangent⟩
  exact Eventually.of_forall fun z => by simp [diffusion,rowEnergy,sigmaRow,sq]

theorem square_sigma (d : TangentialDriver p κ T) (j k : Fin 3) :
    MemLp (sigmaRow y i j k) 2 p.physicalTime.law := by
  have m : Measurable (frequency y i) := by
    unfold frequency
    simp only [d.rate]
    fun_prop
  have a := p.amplitude_two m d.positive (momentum_test y i j) k
  change MemLp (sigmaRow y i j k) 2 Q
  exact a.ae_eq (Eventually.of_forall fun z => by simp [amplitude,momentum_rot,sigmaRow,sigma])

theorem bounded (d : TangentialDriver p κ T) (j : Fin 3) (n : ℕ) :
    ∃ X, Row p.physicalTime available T (boundedRow κ j n) X := by
  have := p.finite
  exact row_exists (fun k => d.tangent k k)
    (fun k => p.continuous_weight ((clipped_continuous κ n j k).comp continuous_snd.snd))

/-- Integrating the original angular coefficients against the normalized
martingales gives back exactly the Cartesian momentum noise. This covers
the singular inverse-cubic rate by square-integrable approximation. -/
theorem recover (d : TangentialDriver p κ T) (j : Fin 3) :
    SquareRow p.physicalTime available T (sigmaRow y i j) (noise y i j) := by
  have := p.finite
  exact (d.matrix j).recover (d.bounded j) (bounded_fixed _ d.nonnegative j)
    (d.square_sigma j) (fun n l z => clipped_error d.rate n j l z.2)
    (fun l z => clipped_eventually d.rate j l z.2)

end TangentialDriver

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
