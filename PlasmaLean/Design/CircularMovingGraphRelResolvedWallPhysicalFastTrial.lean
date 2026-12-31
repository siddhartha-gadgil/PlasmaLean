/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInverse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSource
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularProfile

/-! # Radial comparison functions for the high-scattering limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- Smooth, compactly supported and invariant under momentum rotations. -/
structure RadialTrial (χ : Weight) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (χ i)
  compact : ∀ i, HasCompactSupport (χ i)
  isotropic : ∀ i t x p u, ‖p‖ = ‖u‖ → χ i (t,x,p) = χ i (t,x,u)

theorem RadialTrial.test {χ : Weight} (h : RadialTrial χ) : Test χ :=
  ⟨fun i => (h.smooth i).continuous,h.compact⟩

def timeSlope (χ : Weight) (t : ℝ) (z : Phase) :=
  fderiv ℝ (χ z.2.1) (t,z.1,z.2.2) (1,0,0)

/-- Spatial advection and Lorentz force left over from the local ODE. -/
def drag (χ : Weight) (m q : Fin 6 → ℝ) (E B : Flight.Field) (t : ℝ) :=
  timeSlope χ t - eval (stream m q E B χ) t

def radialSeed {r : Preparation} {c : ℝ} (x : Zone r c 1) (e : ℝ) (W : Data)
    (z : Phase) := piece x e W .scalar z.2.1 z.1 z.2.2

/-- Arbitrarily accurate local homogeneous evolutions, measured in the
full-space L² norm. Neither the trial nor its error depends on a field. -/
def Approx (G : ℝ → Cell → Cell) (q : Fin 6 → ℝ) (T ρ M N P L : ℝ)
    (Z : Phase → ℝ) (η : ℝ) : Prop :=
  ∃ χ : Weight, ∃ h : RadialTrial χ, Bound (eval χ 0 - Z) η ∧
    (∀ t ∈ Icc 0 T, Truncated L (h.test.density t)) ∧
    ∀ (a : Mild.Source q T ρ M N P G) t, t ∈ Ioo 0 T →
      Bound (collision a t (h.test.density t) - timeSlope χ t) η

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
