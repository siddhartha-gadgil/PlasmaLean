/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathVector

/-! # Momentum tests and the collisionless relativistic Lorentz equation -/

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

/-- Lorentz force in units of (keV/c)/s. -/
def lorentz (y : SI.System W) (i : Fin 4) (x : State) :=
  SI.force (SI.charge i) i (y.E x.1 x.2.1) (y.B x.1 x.2.1) x.2.2

def momentumJet (y : SI.System W) (i : Fin 4) (j : Fin 3) :=
  tensor y i 1 1 (EuclideanSpace.proj (𝕜:=ℝ) j)

theorem momentum_test (y : SI.System W) (i : Fin 4) (j : Fin 3) :
    momentumJet y i j ∈ tests y i :=
  tensor_mem y i contDiff_const contDiff_const (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff

theorem momentum_first (y : SI.System W) (i : Fin 4) (j : Fin 3) (x : State) :
    (momentumJet y i j).1 x = x.2.2 j := by
  simp [momentumJet,tensor,pairRead]

theorem momentum_drift (y : SI.System W) (i : Fin 4) (j : Fin 3) (x : State) :
    (momentumJet y i j).2.1 x = lorentz y i x j +
      y.ν i ‖x.2.2‖ * Bath.AngleTest.lap (EuclideanSpace.proj (𝕜:=ℝ) j) x.2.2 := by
  obtain ⟨t,a,b⟩ := x
  simp only [momentumJet,tensor,generator_si,ContinuousLinearMap.fderiv]
  simp [lorentz]

def particleForce (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :=
  lorentz y i (t,(travel z t).2)

/-- Without scattering, the momentum itself is absolutely continuous
and satisfies the full Lorentz equation, including both endpoint phases
in the integrated statement. -/
theorem Ledger.collisionless (p : Ledger D y i univ P Q)
    (e : ∀ q : Space, y.ν i ‖q‖ = 0) :
    ∀ᵐ z ∂P, Primitive (particleMomentum z) (particleForce y i z)
      (z first).1 (z last).1 := by
  have h (j : Fin 3) := p.on_lifetime (momentum_test y i j)
    (fun _ => by simp [Transition.Jet.bracket,frequency,e])
  filter_upwards [p.motion,ae_all_iff.mpr h] with z m k
  apply vector_primitive m.ordered
  intro j
  simpa only [lived,particleMomentum,particleForce,momentum_first,momentum_drift,e,zero_mul,add_zero]
    using k j

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
