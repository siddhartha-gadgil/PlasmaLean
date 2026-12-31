/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnStock

/-! # Integrate the reference electron step on arbitrary cuts -/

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
variable {n P m₀ C l H : ℝ} {z : Space} {A : Space →ₗ[ℝ] Space}

def amount (v : Device τ β) (Λ : ℝ) (z : Space) := LaunchStress.step v (Λ⁻¹ • z)

theorem amount_nonneg (v : Device τ β) (Λ : ℝ) (z : Space) :
    amount v Λ z ∈ Icc (0:ℝ) 1 := by
  unfold amount LaunchStress.step
  split_ifs <;> norm_num

theorem amount_off (d : Loaded b W S w Λ) (h : z ∉ expand Λ W) :
    (∫ p : Space, launch x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w/Λ))) (z,2,p)) = amount v Λ z := by
  simp only [d.initial.exact_off z h]
  have a : (initialLaw x 2).real univ = 1 := congrFun (initial_counts x) 2
  simpa only [integral_const, smul_eq_mul,
    mul_one,a,amount] using dist_eval x (amount v Λ z) 2 (fun _ => 1) measurable_const

theorem amount_eq (v : Device τ β) (Λ : ℝ) :
    amount v Λ =
      (scaledInner v.v Λ).indicator (fun _ => (1 : ℝ)) +
      (scaledOuter v.v Λ \ scaledInner v.v Λ).indicator (fun _ => (0.9 : ℝ)) := by
  funext a
  classical
  change (if a ∈ scaledInner v.v Λ then 1 else if a ∈ scaledOuter v.v Λ then 0.9 else 0) = _
  by_cases i : a ∈ scaledInner v.v Λ <;> by_cases o : a ∈ scaledOuter v.v Λ <;>
    simp [i,o]

theorem amount_cut (v : Device τ β) (p : 0 < Λ) (D : Set Space) :
    Integrable (amount v Λ) ∧ (∫ a in D, amount v Λ a) = referenceStock v Λ D := by
  have i := Sharp.inner_meas v Λ
  have o := (Sharp.outer_meas v Λ).diff i
  have a := (integrable_indicator_iff i).mpr
    (integrableOn_const (C:=(1:ℝ)) (Sharp.inner_finite v p))
  have b := (integrable_indicator_iff o).mpr
    (integrableOn_const (C:=(0.9:ℝ)) (Sharp.shell_finite v p))
  rw [amount_eq]
  refine ⟨a.add b,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add a.integrableOn b.integrableOn,
    setIntegral_indicator i,setIntegral_indicator o,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ (0.9 : ℝ),referenceStock]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
