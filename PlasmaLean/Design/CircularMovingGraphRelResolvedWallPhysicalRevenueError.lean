/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueCell

/-! # Local squared errors for counters depending on the charged populations -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

variable {s : Sensors} {P : Parameters} {m n : Space → Cell}

/-- A single phase norm controls all cuts, even if the neutron
histories have completely different spatial supports. -/
theorem Blind.gap (i : Blind G) (l : LipschitzWith C G)
    (a : ∀ x, Operation.Covered P s L (m x)) (b : ∀ x, Operation.Covered P s L (n x))
    (z : AEStronglyMeasurable (fun x => G (m x) - G (n x)) volume)
    (e : Bound f η)
    (h : ∀ᵐ x ∂volume.restrict D, ∀ᵐ p ∂Species.μ,
      f (x, p) = if p.1 ≠ 5 then m x p - n x p else 0) :
    Stability.Error D ((C:ℝ)^2 * (Species.μ.real (allSlots L) * η^2))
      (fun x => G (m x) - G (n x)) := by
  have t := (memLp_two_iff_integrable_sq e.mem.aestronglyMeasurable).mp e.mem
  have j := setIntegral_le_integral (s:=D ×ˢ allSlots L) t
    (ae_of_all _ fun _ => sq_nonneg _)
  have t' := (show Integrable _ (Species.ν.restrict (D ×ˢ allSlots L)) from t.integrableOn)
  have k : Species.ν.restrict (D ×ˢ allSlots L) =
      (volume.restrict D).prod (Species.μ.restrict (allSlots L)) :=
    (Measure.prod_restrict _ _).symm
  rw [k] at t' j
  rw [integral_prod _ t'] at j
  have p := (t'.integral_prod_left.const_mul
    (Species.μ.real (allSlots L))).const_mul ((C:ℝ)^2)
  have a' : ∀ᵐ x ∂volume.restrict D,
      (G (m x) - G (n x)) ^ 2 ≤ (C:ℝ)^2 * (Species.μ.real (allSlots L) *
        ∫ y in allSlots L, f (x,y) ^ 2 ∂Species.μ) := by
    filter_upwards [h,t'.prod_right_ae] with x q w
    exact i.cell (g:=fun t => f (x,t)) l (a x) (b x) q w
  have v : IntegrableOn (fun x => (G (m x) - G (n x))^2) D := by
    refine p.mono' (z.pow 2).restrict ?_
    filter_upwards [a'] with x y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact y
  refine ⟨(memLp_two_iff_integrable_sq z.restrict).mpr v,(integral_mono_ae v p a').trans ?_⟩
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (j.trans e.integral) ENNReal.toReal_nonneg) (sq_nonneg _)

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
