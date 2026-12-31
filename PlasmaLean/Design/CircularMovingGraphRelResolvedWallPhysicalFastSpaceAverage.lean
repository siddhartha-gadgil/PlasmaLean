/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpacePrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMeshExistence
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipZero

/-! # Approximation of Lipschitz momentum profiles by smooth spatial weights -/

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

theorem Mesh.average (m : Mesh R h I G C)
    (X : Space → Species.Momentum → ℝ)
    (p : 0 ≤ K) (l : ∀ z z', eLpNorm (X z - X z') 2 Species.μ ≤
      ENNReal.ofReal (K * dist z z'))
    (v : ∀ z, R < ‖z‖ → eLpNorm (X z) 2 Species.μ = 0) (z : Space) :
    eLpNorm ((∑ j ∈ I, G j z • X j) - X z) 2 Species.μ ≤
      ENNReal.ofReal (K * h) := by
  have e : (∑ j ∈ I, G j z • X j) - X z =ᵐ[Species.μ]
      ∑ j ∈ I, G j z • (X j - X z) := by
    simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    by_cases q : ‖z‖ < R+1
    · rw [m.one z q,one_smul]
    have a := (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp
      (v z (by linarith only [le_of_not_gt q]))
    filter_upwards [a] with y u
    simp [u]
  rw [eLpNorm_congr_ae e]
  refine (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  let B := ENNReal.ofReal (K * h)
  have k (i) (a : i ∈ I) :
      eLpNorm (G i z • (X i - X z)) 2 Species.μ ≤ ENNReal.ofReal (G i z) * B := by
    rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (m.sign i a z)]
    by_cases w : G i z = 0
    · simp [w]
    apply mul_le_mul_right
    apply (l i z).trans
    rw [dist_comm]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (m.near i a z (subset_tsupport _ w)).1 p)
  refine (Finset.sum_le_sum k).trans ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i u => m.sign i u z)]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (m.sum z))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
