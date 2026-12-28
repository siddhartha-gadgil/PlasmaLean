/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathTests

/-! # Exact displacement and work laws in SI units on every lifetime interval -/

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

/-- Position in metres in the laboratory frame. -/
def particlePosition (z : Book) (t : ℝ) := (travel z t).2.1

/-- Momentum in keV/c in the laboratory frame. -/
def particleMomentum (z : Book) (t : ℝ) := (travel z t).2.2

/-- Relativistic velocity in metres per second. -/
def particleVelocity (i : Fin 4) (z : Book) (t : ℝ) := SI.speed i (particleMomentum z t)

/-- Relativistic kinetic energy in joules. -/
def particleEnergy (i : Fin 4) (z : Book) (t : ℝ) := SI.kinetic i (particleMomentum z t)

/-- Signed electric power in watts, with the species charge including its sign. -/
def electricPower (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :=
  SI.charge i * ⟪y.E t (particlePosition z t),particleVelocity i z t⟫

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The energy equation involves the signed work, without any
contribution from either the magnetic force or angular scattering. -/
theorem energy_balance :
    ∀ᵐ z ∂P, IntegrableOn (electricPower y i z) (lived z) ∧
      ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
        particleEnergy i z s - particleEnergy i z r =
          ∫ t in Ioc r s, electricPower y i z t :=
  p.on_lifetime (energy_test y i) (fun _ => by simp [Transition.Jet.bracket])

/-- The velocity is continuous, including at entry and removal. -/
theorem velocity_continuous :
    ∀ᵐ z ∂P, ContinuousOn (particleVelocity i z) I := by
  filter_upwards [p.continuous_paths] with z h
  exact (SI.speed_smooth i).continuous.comp_continuousOn h.1.snd.snd

/-- Full vector displacement along the measured velocity field. -/
theorem displacement :
    ∀ᵐ z ∂P, ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
      particlePosition z s - particlePosition z r = ∫ t in Ioc r s, particleVelocity i z t := by
  have c (j : Fin 3) := p.on_lifetime (position_test y i j)
    (fun _ => by simp [Transition.Jet.bracket])
  filter_upwards [ae_all_iff.mpr c,p.velocity_continuous,p.inside] with z h k v
  intro r s a _ b
  have q : Icc r s ⊆ I :=
    Icc_subset_Icc ((v first).1.1.trans a) (b.trans (v last).1.2)
  have u : IntegrableOn (particleVelocity i z) (Ioc r s) :=
    (k.mono q).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  ext j
  let f : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  change f (particlePosition z s - particlePosition z r) = f (∫ t in Ioc r s, particleVelocity i z t)
  rw [map_sub,← f.integral_comp_comm u]
  exact (h j).2 r s a ‹r ≤ s› b

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
