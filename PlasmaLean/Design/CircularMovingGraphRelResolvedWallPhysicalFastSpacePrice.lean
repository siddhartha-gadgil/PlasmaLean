/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceSeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceZero

/-! # A uniform spatial Lipschitz constant for the radial reaction and its slope -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}
open Pulse.Exterior (value dt)

variable {P : Space → Pulse.Exterior.Profile} {B : Space → ℝ → Cell}
    {R h C : ℝ} {G : Space → Space → ℝ} {I : Finset Space}

theorem spatial_price (d : Loaded b W S w Λ) (L : ℝ)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C > (0 : ℝ), ∀ {P : Space → Pulse.Exterior.Profile} {B : Space → ℝ → Cell},
      (∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z)) →
      (∀ z y, value (P z) 0 y =
        radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z, y)) →
      ∀ z z' : Space, ∀ t ∈ Icc (0 : ℝ) 10,
        eLpNorm (value (P z) t - value (P z') t) 2 Species.μ ≤
          ENNReal.ofReal (C * dist z z') ∧
        (t ∈ Ioo 0 10 → eLpNorm (dt (P z) t - dt (P z') t) 2 Species.μ ≤
          ENNReal.ofReal (C * dist z z')) := by
  obtain ⟨K,p,k⟩ := costAt b L hi
  obtain ⟨D,u,l⟩ := seed_price d
  let A := (D+1) * Real.exp (K*10)
  have a : 0 < A := by unfold A; positivity
  refine ⟨A*(K+1),by positivity,?_⟩
  intro P B r i z z' t h
  have g (w) : value (P w) 0 = sectionSeed d w := funext (i w)
  obtain ⟨e,c⟩ := flow_cost k (r z) (r z') h
  rw [g,g] at e
  have b₁ : eLpNorm (value (P z) t - value (P z') t) 2 Species.μ ≤
      ENNReal.ofReal (A * dist z z') := by
    refine (e.trans (mul_le_mul' (l z z') le_rfl)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg u dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    rw [show A = (D+1)*Real.exp (K*10) from rfl,mul_right_comm D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 p))
      (Real.exp_pos _).le (by positivity)) dist_nonneg
  constructor
  · apply b₁.trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right a.le (le_add_of_nonneg_left p)) dist_nonneg)
  intro w
  refine ((c w).trans (mul_le_mul' b₁ le_rfl)).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg a.le dist_nonneg),mul_right_comm A]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) a.le) dist_nonneg)

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
