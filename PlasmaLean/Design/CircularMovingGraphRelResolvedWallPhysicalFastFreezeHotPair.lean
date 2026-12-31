/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelPaid

/-! # Excess birth energy at a fixed accepted incident pair -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Rel.Kernel.Local

/-- Use the accepted 8.9 keV floor in the barycentric frame. -/
theorem excess_pair {z : Space × Space} (n : Local.accepted c z ≠ 0) :
    bornK z ≤ 3555.584 + 0.7965 * Operation.fuelK z := by
  have t : (0:ℝ) < 15 := by norm_num
  obtain ⟨v,rfl⟩ := momenta_onto t z
  rw [accepted_momenta c t] at n
  obtain ⟨i,a,e,r,_⟩ := Kernel.alpha_birth t n
  have h {m : ℝ} (b : 0 < m) (x : Space) : shellK m (m • x) = Collision.K m x := by
    change Collision.H m (m • x) - m = _
    rw [Collision.H_scaled b,Collision.K,mul_sub,mul_one]
  have f : Operation.fuelK (momenta 15 v) = i.I := by
    rw [e]
    exact congrArg₂ (· + ·) (h Collision.positive.1 i.u) (h Collision.positive.2.1 i.v)
  rw [(born_scaled t n).1,r,f]
  linarith only [(i.mean_bounds a).2,a.1]

theorem excess_weight (P : Parameters) (z : Space × Space) :
    (scaledRate P.c P.q * bornK) z ≤ 3500 * scaledRate P.c P.q z +
      P.K * (55.584 + 0.7965 * Operation.fuelK z) := by
  have k := (scaledRate_bound P.hc P.q).bound z
  have h : 0 ≤ Operation.fuelK z := add_nonneg (shellK_nonneg ..) (shellK_nonneg ..)
  have g : 0 ≤ 55.584 + 0.7965 * Operation.fuelK z := by positivity
  by_cases n : Local.accepted P.c z = 0
  · simp only [Pi.mul_apply,scaledRate,n,mul_zero,zero_mul,zero_add]
    exact mul_nonneg P.nonneg.1 g
  have m : 0 ≤ bornK z - 3500 := by linarith only [(accepted_moments n).2.1.1]
  have j : scaledRate P.c P.q z ≤ P.K := (le_abs_self _).trans k
  have e : bornK z - 3500 ≤ 55.584 + 0.7965 * Operation.fuelK z := by
    linarith only [excess_pair n]
  simp only [Pi.mul_apply]
  linarith only [mul_le_mul j e m P.nonneg.1]

theorem born_bounded (P : Parameters) :
    BoundedPair (scaledRate P.c P.q * bornK) (P.K * 3900) := by
  refine ⟨(scaledRate_bound P.hc P.q).meas.mul tests_continuous.2.1.measurable,fun z => ?_⟩
  by_cases n : Local.accepted P.c z = 0
  · simp only [Pi.mul_apply,scaledRate,n,mul_zero,zero_mul,norm_zero]
    exact mul_nonneg P.nonneg.1 (by norm_num)
  rw [Pi.mul_apply,norm_mul]
  have b := (accepted_moments n).2.1
  have k : ‖bornK z‖ ≤ 3900 := by
    rw [Real.norm_of_nonneg (by linarith only [b.1] : 0 ≤ bornK z)]
    exact b.2
  exact mul_le_mul ((scaledRate_bound P.hc P.q).bound z) k (norm_nonneg _) P.nonneg.1

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
