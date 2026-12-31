/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthGateCount

/-! # Reflection at an exterior tangent ball -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {O : Set Space} {R : ℝ} {z y : Space}

private theorem opposite (p : 0 < R) (q : ‖z - y‖ ^ 2 + r ^ 2 ≤ R ^ 2)
    (c : ball y R ⊆ Oᶜ) {w : Space} (g : ‖z - w‖ < r) (a : w ∈ O) :
    z + z - w ∉ O := by
  have lower (u : Space) (b : u ∈ O) : R ^ 2 ≤ ‖u-y‖ ^ 2 := by
    apply pow_le_pow_left₀ p.le _ 2
    exact le_of_not_gt (fun i => c (mem_ball.mpr ((dist_eq_norm ..).trans_lt i)) b)
  intro b
  have k := parallelogram_law_with_norm ℝ (z - y) (z - w)
  rw [show z - y+(z - w) = z + z - w-y by abel,show z - y-(z - w) = w-y by abel] at k
  have t := pow_lt_pow_left₀ g (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  linarith only [q,k,t,lower w a,lower _ b]

theorem exterior_half (p : 0 < R) (e : 0 < r) (m : MeasurableSet O)
    (q : ‖z - y‖ ^ 2 + r ^ 2 ≤ R ^ 2) (c : ball y R ⊆ Oᶜ) :
    fraction r O z ≤ 1 / 2 := by
  let f := O.indicator (fun w => Mollifier.density r (z - w))
  have i : Integrable f := (Mollifier.shift e z).indicator m
  have k : ∫ w, f w = fraction r O z := integral_indicator m
  have j : ∀ w, f w + f (z + z - w) ≤ Mollifier.density r (z - w) := by
    intro w
    have d : Mollifier.density r (z-(z + z - w)) = Mollifier.density r (z - w) := by
      simp only [show z-(z + z - w) = -(z - w) by abel,Mollifier.density,Mollifier.height,norm_neg]
    by_cases b : ‖z - w‖ < r
    · by_cases a : w ∈ O
      · simp [f,a,opposite p q c b a]
      simp only [f,indicator_of_notMem a,Set.indicator,d,zero_add]
      split <;> simp [Mollifier.nonneg e]
    simp [f,Set.indicator,d,Mollifier.zero e (le_of_not_gt b)]
  have u := integral_mono (i.add (i.comp_sub_left (z+z))) (Mollifier.shift e z) j
  simp only [Pi.add_apply] at u
  rw [integral_add i (i.comp_sub_left (z+z)),integral_sub_left_eq_self f,
    integral_sub_left_eq_self,k,Mollifier.probability e] at u
  linarith only [u]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
