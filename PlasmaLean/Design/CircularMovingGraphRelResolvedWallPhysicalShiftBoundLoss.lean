/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftContact

/-! # The negative signed SI source is dominated by the occupied phase law -/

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
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

/-- On each observed momentum cap the full thermal removal rate is bounded
by a multiple of the present population. The price is independent of scattering. -/
theorem loss_ae (r : Physical d L hi α K) (o : Cuts.Regular D)
    (i : Fin 4) (s t : ℝ) :
    ∀ᵐ z ∂Gross.Tree.Kinetic.box D r.system i s t,
      -signed r.system i z ≤ WallBirth.removal b.P * Gross.Tree.Kinetic.plasma r.system i z := by
  have := phase_finite o r.system i
  have h := measurableSet_le (signed_meas r.system i).neg
    ((plasma_meas r.system i).const_mul (WallBirth.removal b.P))
  apply (Measure.ae_prod_iff_ae_ae h).mpr
  filter_upwards with u
  apply (Measure.ae_prod_iff_ae_ae (h.preimage measurable_prodMk_left)).mpr
  filter_upwards with a
  have k := species_ae (WallBirth.shifted v.a.p
    (r.packed_cells.packed u (SI.light⁻¹ • a))) i.castSucc.castSucc
  rw [PhaseMoment.cap]
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae k,
    ae_restrict_of_ae (r.thermal.density i u a), ae_restrict_of_ae (r.thermal.source i u a)]
    with p hp g h₁ h₂
  rw [indicator_of_mem hp] at h₁ h₂
  simp only [Pi.neg_apply,Gross.Tree.Kinetic.signed,Gross.Tree.Kinetic.plasma,Gross.Tree.density,Cuts.part,Pi.one_apply,one_mul]
  rw [← h₁, ← h₂]
  linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 20) g]

/-- Removal domination holds on arbitrary measurable cells in time, position and
momentum, including cells touching the entry or terminal time. -/
theorem loss_measure (r : Physical d L hi α K) (o : Cuts.Regular D)
    (i : Fin 4) (s t : ℝ) :
    Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D r.system i s t)
        (-signed r.system i) ≤
      ENNReal.ofReal (WallBirth.removal b.P) • occupied D r.system i s t := by
  apply Measure.le_iff.mpr
  intro U m
  rw [smul_apply,smul_eq_mul,Gross.Tree.Kinetic.occupied,Gross.Tree.Kinetic.weight,Gross.Tree.Kinetic.weight,
    withDensity_apply _ m, withDensity_apply _ m,
    ← lintegral_const_mul _ (plasma_meas r.system i).ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (loss_ae r o i s t)] with z h
  rw [← ENNReal.ofReal_mul (show 0 ≤ WallBirth.removal b.P from abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
