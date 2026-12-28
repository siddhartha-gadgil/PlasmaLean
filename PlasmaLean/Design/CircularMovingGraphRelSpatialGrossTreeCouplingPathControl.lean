/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathElectric

/-! # Uniform control of radial acceleration and signed power, including the collisionless case -/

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

/-- Bounds from the kinetic model and any supplied field ceiling
are available on the same trajectory law. -/
structure Controlled (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book) : Prop
    extends Dynamics D y i P where
  caps : ∀ᵐ z ∂P, Magnitude y i z ∧ Bounds y i z (y.u i).M ∧
    ∀ t ∈ I, ‖particleForce y i z t‖ ≤ (y.u i).M
  field : ∀ E : ℝ, (∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, ‖y.E t x‖ ≤ E) →
    ∀ᵐ z ∂P, Bounds y i z (accelerationCap i E)
  collisionless : (∀ q : Space, y.ν i ‖q‖ = 0) →
    ∀ᵐ z ∂P, Primitive (particleMomentum z) (particleForce y i z) (z first).1 (z last).1

theorem Ledger.path_control (p : Ledger D y i univ P Q) (r : KineticBalance D y i R) :
    Controlled D y i P :=
  ⟨p.dynamics r,p.caps,fun _ => p.electric_caps,p.collisionless⟩

/-- When there is no angular diffusion even the full momentum vector
has bounded increments, with the actual Lorentz force as derivative. -/
theorem Controlled.collisionless_bound (p : Controlled D y i P)
    (e : ∀ q : Space, y.ν i ‖q‖ = 0) :
    ∀ᵐ z ∂P, ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
      ‖particleMomentum z s - particleMomentum z r‖ ≤ (y.u i).M * (s-r) := by
  filter_upwards [p.histories,p.caps,p.collisionless e] with z h b v
  obtain ⟨_,k,_,_,_,w,_⟩ := h
  have d (a : Stamp) : (z a).1 ∈ I := by
    rw [← k]
    exact (w _ a.property).1
  intro r s a m c
  have j : Ioc r s ⊆ I := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc ((d first).1.trans a) (c.trans (d last).2))
  have l : volume (Ioc r s) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have g := norm_setIntegral_le_of_norm_le_const l (fun t ht => b.2.2 t (j ht))
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr m)] at g
  rw [v.change _ _ a m c]
  exact g

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
