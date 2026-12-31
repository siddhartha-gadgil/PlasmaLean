/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInvariant
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryBilledRate

/-! # The radial launch preserves every scalar species count -/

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



theorem radial_count {X : Total} (y : Isotropic d L hi Y)
    (e : ⇑X =ᵐ[Species.ν] ⇑(Y 0)) :
    ∀ᵐ z, ∀ i : Fin 6, rawCount (atPoint X z) i =
      rawCount (atPoint d.profile.data.total z) i := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,
    Measure.ae_ae_of_ae_prod (e.trans y.initial),
    RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with z a b j k i
  let f := fun p : Space => launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,i,p)
  have n : (fun p : Space => atPoint d.profile.data.total z (i,p)) =ᵐ[volume] f :=
    species_ae (j.trans k) i
  have m : Integrable f := (Measure.ae_count_iff.mp
    (L1.integrable_coeFn (atPoint d.profile.data.total z)).prod_right_ae i).congr n
  exact (integral_congr_ae (species_ae (a.trans b) i)).trans
    ((scalar_integral m).trans (integral_congr_ae n.symm))

theorem gate_below {X : Cell} (g : rawCount X 2 ≤ 0.6) (a : Calibrated) :
    rawGate a X = 0 := by
  have j := Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr g) (show 0 ≤ (0.15:ℝ)⁻¹ by norm_num))
  simp only [rawGate,j,mul_zero,zero_mul]

theorem Quiet.gate (q : Quiet d A) {X : Total}
    (y : Isotropic d L hi Y) (e : ⇑X =ᵐ[Species.ν] ⇑(Y 0)) :
    ∀ᵐ z, z ∈ expand Λ A → rawGate v.a.p (atPoint X z) = 0 := by
  filter_upwards [q,radial_count y e] with z j k l
  exact gate_below (by rw [k]; exact j l) _

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
