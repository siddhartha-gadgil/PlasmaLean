/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathField

/-! # Smooth radial tests with a bound uniform at the singular origin -/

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

open Fields.QSRank
variable {m₀ : ℝ}

/-- A positive surrogate rest energy regularizes the momentum norm.
The gradient has norm at most one uniformly in this parameter. -/
theorem shell_derivative (e : 0 < m₀) (p h : Space) :
    fderiv ℝ (Capped.shellEnergy m₀) p h = ⟪Capped.speedField m₀ p,h⟫ := by
  have f := (hasFDerivAt_id (𝕜:=ℝ) p).norm_sq
  have g : HasFDerivAt (Capped.shellEnergy m₀) _ p :=
    (f.const_add (m₀^2)).sqrt (by dsimp; positivity)
  rw [g.fderiv]
  simp [Capped.speedField,Capped.shellEnergy,real_inner_smul_left]
  ring

/-- The magnetic part has zero pairing with every regularized radial
gradient, regardless of the actual species rest energy. -/
theorem radial_force (y : SI.System W) (i : Fin 4) (m : ℝ) (x : State) :
    ⟪Capped.speedField m x.2.2,lorentz y i x⟫ =
      ⟪Capped.speedField m x.2.2,electricForce y i x.1 x.2.1⟫ := by
  rw [lorentz,SI.force,electricForce,real_inner_smul_right,inner_add_right,
    real_inner_smul_right,SI.speed,Capped.speedField,Capped.speedField,
    cross_smul_l,cross_smul_l,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_left,Fields.inner_cross_left_self]
  ring

theorem radial_test (y : SI.System W) (i : Fin 4) (e : 0 < m₀) :
    ((fun z : State => Capped.shellEnergy m₀ z.2.2),
     (fun z => ⟪Capped.speedField m₀ z.2.2,electricForce y i z.1 z.2.1⟫), 0) ∈ tests y i := by
  have b : tensor y i 1 1 (Capped.shellEnergy m₀) =
      ((fun z : State => Capped.shellEnergy m₀ z.2.2),
       (fun z => ⟪Capped.speedField m₀ z.2.2,electricForce y i z.1 z.2.1⟫), 0) := by
    ext z k
    · simp [tensor,pairRead]
    · obtain ⟨t,x,p⟩ := z
      have a : Bath.AngleTest.lap (Capped.shellEnergy m₀) p = 0 :=
        SI.lap_zero (fun _ _ h => by rw [Capped.shellEnergy,Capped.shellEnergy,h]) p
      simp [tensor,generator_si,a,shell_derivative e]
      exact radial_force y i m₀ (t,x,p)
    have h : Bath.AngleTest.curve (Capped.shellEnergy m₀) k z.2.2 =
        fun _ => Capped.shellEnergy m₀ z.2.2 := by
      funext t
      change Capped.shellEnergy m₀ (Bath.turn t (k,true) z.2.2) = _
      rw [Capped.shellEnergy,Capped.shellEnergy,Bath.turn_norm_sq]
    simp [tensor,rotation,h]
  rw [← b]
  exact tensor_mem y i contDiff_const contDiff_const (Capped.shell_smooth e)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
