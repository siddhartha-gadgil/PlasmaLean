/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionBounds

/-! # Rate-explicit lower bound for the emerging magnetic response -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

open Spectral.Full (realTime)
variable (d : Loaded b W S w Λ)

def anchor :=
  min (pairing d 0 1) (pairing d 2 1)

theorem anchor_pos : 0 < anchor d :=
  lt_min (pairing_pos d (.inl rfl) zero_lt_one) (pairing_pos d (.inr rfl) zero_lt_one)

theorem delayed_single {i : Fin 6} (r : i = 0 ∨ i = 2)
    (p : s ∈ Ioc (0:ℝ) 1) (j : 0 ≤ t) :
    s * min 1 t * anchor d ≤ pairing d i (ENNReal.ofReal s * ENNReal.ofReal t) := by
  have v : anchor d ≤ pairing d i 1 := by
    rcases r with rfl|rfl
    · exact min_le_left ..
    exact min_le_right ..
  rw [← ENNReal.ofReal_mul p.1.le]
  refine le_trans ?_ (pairing_lower d r (mul_nonneg p.1.le j))
  apply mul_le_mul _ v (anchor_pos d).le (le_min zero_le_one (mul_nonneg p.1.le j))
  rw [mul_min_of_nonneg _ _ p.1.le,mul_one]
  exact min_le_min p.2 le_rfl

theorem delayed_floor (h : ∀ i, 0 ≤ α i) (p : s ∈ Ioc (0:ℝ) 1) (j : 0 ≤ t) :
    ((s-s^2)*(min 1 ((α 0+α 2)*t)*anchor d)) ≤ delayed d (realTime α t) s := by
  have k := add_le_add (delayed_single d (.inl rfl) p (mul_nonneg (h 0) j))
    (delayed_single d (.inr rfl) p (mul_nonneg (h 2) j))
  rw [delayed_eq d _ p.1,realTime,realTime]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr p.2))
  rw [← add_mul _ _ (anchor d),← mul_add,add_mul (α 0)]
  calc
    _ = (1-s)*(s*min 1 (α 0*t+α 2*t)*anchor d) := by ring
    _ ≤ _ := by
      have v := sub_nonneg.mpr p.2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Relaxation.min_add (mul_nonneg (h 0) j)
          (mul_nonneg (h 2) j)) p.1.le) (anchor_pos d).le) v

theorem crossLoss_floor (h : ∀ i, 0 ≤ α i) (p : 0 ≤ t) :
    anchor d/6 * min 1 ((α 0+α 2)*t) ≤ crossLoss d (realTime α t) := by
  let m := min 1 ((α 0+α 2)*t)*anchor d
  have j : IntegrableOn (fun s => (s-s^2)*m) (Ioc (0:ℝ) 1) :=
    ((show Continuous (fun s : ℝ => (s-s^2)*m) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
  rw [crossLoss_formula]
  refine le_trans ?_ (integral_mono_ae j
    ((delayed_cont d _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s i => delayed_floor d h i p))
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable ..)
      ((show Continuous (fun s : ℝ => s^2) by fun_prop).intervalIntegrable ..),integral_id,integral_pow]
  unfold m
  norm_num
  exact le_of_eq (by ring)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
