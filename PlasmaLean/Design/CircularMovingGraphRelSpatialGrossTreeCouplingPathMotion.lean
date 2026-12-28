/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathCalculus

/-! # Pathwise relativistic motion and signed work from creation to removal -/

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

/-- Position is differentiable with the actual velocity, with relative
derivatives at creation and removal. Energy is absolutely continuous
and its derivative is the signed power almost everywhere in time.
All identities on subintervals hold on the same history. -/
structure Motion (y : SI.System W) (i : Fin 4) (z : Book) : Prop where
  ordered : (z first).1 ≤ (z last).1
  continuous : ContinuousOn (particleVelocity i z) (Icc (z first).1 (z last).1)
  velocity : ∀ t ∈ Icc (z first).1 (z last).1,
    HasDerivWithinAt (particlePosition z) (particleVelocity i z t)
      (Icc (z first).1 (z last).1) t
  displacement : ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
    particlePosition z s - particlePosition z r = ∫ t in Ioc r s, particleVelocity i z t
  absolute : AbsolutelyContinuousOnInterval (particleEnergy i z) (z first).1 (z last).1
  integrable : IntegrableOn (electricPower y i z) (lived z)
  power : ∀ᵐ t ∂volume.restrict (lived z),
    HasDerivAt (particleEnergy i z) (electricPower y i z t) t
  work : ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
    particleEnergy i z s - particleEnergy i z r = ∫ t in Ioc r s, electricPower y i z t
  endpoints : (z last).2.1 - (z first).2.1 = (∫ t in lived z, particleVelocity i z t) ∧
    SI.kinetic i (z last).2.2 - SI.kinetic i (z first).2.2 =
      ∫ t in lived z, electricPower y i z t

theorem Ledger.motion (p : Ledger D y i univ P Q) : ∀ᵐ z ∂P, Motion y i z := by
  filter_upwards [p.ordered,p.inside,p.frozen,p.velocity_continuous,p.displacement,p.energy_balance]
    with z m v h c d e
  have a : (z first).1 ∈ I := (v first).1
  have b : (z last).1 ∈ I := (v last).1
  have l := (m _ _ (first_le last)).1.1
  have k := c.mono (Icc_subset_Icc a.1 b.2)
  have q := work_derivative (f:=particleEnergy i z) l e.1
    (fun _ x => e.2 _ _ le_rfl x.1 x.2)
  refine ⟨l,k,fun _ x => velocity_derivative l k (fun _ u => d _ _ le_rfl u.1 u.2) x,
    d,q.1,e.1,q.2,e.2,?_⟩
  have f := h.1 _ ⟨a.1,le_rfl⟩
  have g := h.2 _ ⟨le_rfl,b.2⟩
  have r := d _ _ le_rfl l le_rfl
  have s := e.2 _ _ le_rfl l le_rfl
  rw [particlePosition,particlePosition,f,g] at r
  rw [particleEnergy,particleEnergy,particleMomentum,particleMomentum,f,g] at s
  exact ⟨r,s⟩

/-- One law carries both the conditional kinetic martingale problem
and the individual transport and signed-work equations. -/
structure Dynamics (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book) : Prop
    extends Process D y i P where
  motion : ∀ᵐ z ∂P, Motion y i z
  deterministic : ∀ u ∈ tests y i,
    (∀ x, Transition.Jet.bracket (frequency y i) u u x = 0) →
    ∀ᵐ z ∂P, IntegrableOn (fun t => u.2.1 (travel z t)) (lived z) ∧
      ∀ r ∈ I, ∀ s ∈ I, r ≤ s →
        u.1 (travel z s) - u.1 (travel z r) = along u.2.1 r s z

theorem Ledger.dynamics (p : Ledger D y i univ P Q) (r : KineticBalance D y i R) :
    Dynamics D y i P :=
  ⟨p.process r,p.motion,fun _ => p.deterministic⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
