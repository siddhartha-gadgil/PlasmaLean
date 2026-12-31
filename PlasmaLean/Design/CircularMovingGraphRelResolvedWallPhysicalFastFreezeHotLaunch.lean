/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotCell

/-! # A local kinetic ceiling using both normalized launch packets -/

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



variable {a : Preparation} {N l P q Rₘ B : ℝ} {z : Zone a c N}
    {J₀ : Space} {S₀ : Space →ₗ[ℝ] Space}
    {g : Species.Seed (charges q)} {U : Cell}

theorem fuel_baseline (z : Zone a c N) :
    (1/2 : ℝ) * (∫ u, shellK (calibrated z).D.mass u ∂(calibrated z).D.law) +
    1/2 * (∫ u, shellK (calibrated z).T.mass u ∂(calibrated z).T.law) ≤ 22.5 := by
  have p : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have el : (∫ u, shellK (calibrated z).E.mass u ∂(calibrated z).E.law) =
      z.control.k 0 := by
    simp only [calibrated,normalize,integral_smul_measure,ENNReal.toReal_ofReal zero_le_one,
      smul_eq_mul,one_mul]
    change (∫ u, shellK (restEnergy Bosch.electron) u ∂z.electronFlow 0) = _
    rw [z.electronFlow_eq p]
    exact ((z.control.profile p).mean_eq id).symm.trans (z.control.values p).2.1
  have h := Setup.baseline z
  rw [el,Zone.thermal,thermalStock,z.s.zb,z.s.zf,sub_zero,mul_zero,add_zero,z.initial_fuel] at h
  exact (add_right_cancel h).trans_le (launch_bounds a.ht a.fuel).2.2

theorem prepared_fuel (h : Prepared z q l P Rₘ B J₀ S₀ g) (hl : l ∈ Ioc (0:ℝ) 1)
    (e : ∀ᵐ y ∂Species.μ, U y = g.val y) :
    fuelHeat U ≤ 22.5 * rawCount U 2 := by
  have m : 0 ≤ rawCount U 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [species_ae e 2] with p i
    rw [i]
    exact g.nonneg _
  rw [h.profile] at e
  have j := (Setup.counts e).2.2.trans h.physical.moments.counts.2.2
  rw [j]
  rw [j] at m
  let f := (calibrated z).profile q l P J₀ S₀
  have d : Inventory.read 0 (shellK Collision.D) U = ∫ p, f.D p * shellK Collision.D p :=
    integral_congr_ae ((species_ae e 0).mono fun p a => congrArg (· * shellK Collision.D p) a)
  have t : Inventory.read 1 (shellK Collision.T) U = ∫ p, f.T p * shellK Collision.T p :=
    integral_congr_ae ((species_ae e 1).mono fun p a => congrArg (· * shellK Collision.T p) a)
  rw [fuelHeat,d,t]
  refine (add_le_add (Setup.energy_le (calibrated z).D (by norm_num : (0:ℝ) ≤ 1/2) m _ _ _ hl)
    (Setup.energy_le (calibrated z).T (by norm_num : (0:ℝ) ≤ 1/2) m _ _ _ hl)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (fuel_baseline z) m]

theorem FuelLimit.kinetic (u : FuelLimit d N) :
    ∀ᵐ z, fuelHeat (atPoint d.profile.data.total z) ≤ 22.5 * N := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law,u.2] with z j k i
  have b₀ : Setup.Reading (atPoint d.profile.data.total z) := Setup.point d.profile d.width z (j.trans k)
  apply le_trans (b := 22.5 * rawCount (atPoint d.profile.data.total z) 2)
  · have s := d.profile.data.prepared z
    apply prepared_fuel s
    · rw [scale_eq]
      exact cold_range (Mollifier.range d.width _ z)
    · rw [s.profile]
      exact j.trans k
  linarith only [b₀.deuterons,i 0 (.inl rfl)]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
