/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductComplement

/-! # A continuous driver with identity covariance throughout laboratory time -/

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
variable {p : Ledger D y i univ P Q}
    {T : Fin 3 → I → Book → ℝ} {U : Fin 3 → I → Enlarged → ℝ}

def filled (T : Fin 3 → I → Book → ℝ) (U : Fin 3 → I → Enlarged → ℝ) (j : Fin 3) :=
  original (T j) + U j

def isotropic (j k : Fin 3) (_ : Enlarged × ℝ) : ℝ := if j = k then 1 else 0

def extendedSigma (y : SI.System W) (i : Fin 4) (j l : Fin 3) := enlargedRate (sigmaRow y i j l)

theorem TangentialDriver.complete (d : TangentialDriver p κ T)
    (e : ∀ j, Fills P κ j (U j)) (j k : Fin 3) :
    Covariation (labClock (enlargedLaw P)) enlargedPast (filled T U j) (filled T U k)
      (isotropic j k) := by
  have := p.finite
  have b := d.tangent j k
  have a := p.original_bracket b
  have g := (e j).orthogonal b.right
  have h := (e k).orthogonal b.left
  have r := (e j).pair (e k)
  apply ((a.add g).flip.add (h.flip.add r).flip).flip.congr
  refine Eventually.of_forall fun z => ?_
  change (activeProjector κ j k z + 0) + (0 + missing κ j k z) = isotropic j k z
  rw [missing,isotropic]
  ring

theorem TangentialDriver.filled_mixed (d : TangentialDriver p κ T)
    (e : ∀ j, Fills P κ j (U j)) (l j : Fin 3) :
    Covariation (labClock (enlargedLaw P)) enlargedPast (filled T U l)
      (original (noise y i j)) (extendedSigma y i j l) := by
  have := p.finite
  have b := d.mixed l j
  apply ((p.original_bracket b).add ((e l).orthogonal b.right)).congr
  rw [add_zero]
  exact EventuallyEq.rfl

theorem TangentialDriver.filled_matrix (d : TangentialDriver p κ T)
    (e : ∀ j, Fills P κ j (U j)) (j : Fin 3) :
    MatrixLaw (labClock (enlargedLaw P)) enlargedPast
      (original (noise y i j)) (filled T U) (extendedSigma y i j) isotropic := by
  refine ⟨(p.original_bracket (d.matrix j).variance).congr ?_,
    fun l => d.filled_mixed e l j,d.complete e⟩
  refine Eventually.of_forall fun z => ?_
  by_cases h : (z.1.1,z.2) ∈ liveSet <;>
    simp [rowEnergy,extendedSigma,enlargedRate,activeRate,h]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
