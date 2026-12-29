/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxLaunchCap

/-! # Outward derivative for physical velocities and smooth radial momentum observables -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

variable {A U : Set Space} {u : Capped W} {δ : ℝ} {w : Space → ℝ}

theorem Surface.launch_derivative (b : Surface D) (e : Interface W D A U)
    (i : Fin 6) (h : 0 ≤ δ)
    (l : JumpLaw D A U u (ENNReal.ofReal δ • initialLaw z i))
    (v : ∀ p, u.V p = SI.light • Profile.speedVector (masses i) p)
    (r : Radial w) (k : ContDiff ℝ ∞ w) :
    HasDerivWithinAt (release D u w)
      (δ * SI.light * b.area * (moment z i w / 4)) (Ici 0) 0 := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  let : IsFiniteMeasure (ENNReal.ofReal δ • initialLaw z i) :=
    Measure.smul_finite _ ENNReal.ofReal_lt_top.ne
  have y := b.transfer_derivative e (Measure.ae_smul_measure (launch_cap z i)
    (ENNReal.ofReal δ)) k l
  have a : Integrable (fun p => w p * speed (masses i) p) (initialLaw z i) :=
    (supported_int (launch_cap z i) k.continuous).mul_bdd
      (spherical_current (launch z i).spherical (masses_pos i)).1.norm.aestronglyMeasurable
      (c:=1) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ speed (masses i) x from norm_nonneg _)]
        exact (shell_bounds (masses_pos i) x).2)
  rw [integral_smul_measure,ENNReal.toReal_ofReal h,smul_eq_mul] at y
  simp_rw [v,b.positive_scale Spatial.light_pos.le,mul_left_comm _ SI.light,
    integral_const_mul,b.loss_average (launch z i).spherical r k.continuous.measurable a] at y
  simpa only [moment,mul_assoc] using y

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
