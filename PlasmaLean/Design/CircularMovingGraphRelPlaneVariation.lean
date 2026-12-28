/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneTransfer

/-! # The net charge in a forward meridional strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

open Sample

variable {W : Set Space}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {κ : ℝ≥0} {ρ φ w t : ℝ}

variable {τ b : ℝ} {d : Device τ b} {x₀ : Rel.Kernel.Zone d.a c 1}
    {y₀ : Rel.Kernel.Zone d.a c 0.9}
variable (r : MeteredRun d.v d.H x₀ y₀ ε P P₀ R N Q L s rate W C Λ tol)


theorem slab_origin (w : ℝ) : slabAt 0 w = meridionalSlab 0 w := by
  ext z
  simp [slabAt,strip,meridionalSlab,transverse,abs_lt]

theorem strip_origin (w : ℝ) : strip 0 w = Ioo (-w) w := by simp [strip]

variable {η : ℝ}

/-- The width in this comparison equals one light-second, so the
integrated charge is compared with one second of winding current. -/
theorem offset_stock (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ) (sz : 1 ≤ SI.light*Λ)
    (pη : 0 < η) (large : meridianThreshold κ ρ ε η SI.light < d.l)
    (ht : t ∈ Icc 0 10) :
    (∫ z in Ioo (-SI.light) SI.light, ‖offsetNet r t z‖) <
      2 * (η * |linkedSI d ε Λ|) := by
  have cut := plane_restricted (forwardNet_int r t) 0 SI.light
  rw [strip_origin,slab_origin] at cut
  have l := light_pos
  have k := meridional_stock r sh pr sg pl sz (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show SI.light ≤ 40*SI.light by linarith) ht (net_integrable r t) chargeFactor_pos
    (net_bound r t) (net_off r ht)
  have b := meridian_strength sh pr he pl pη l large
  refine (cut.trans ((integral_mono (forwardNet_int r t).norm.restrict
    (net_integrable r t).norm.restrict ?_).trans k)).trans_lt ?_
  · intro z
    change ‖forwardNet r t z‖ ≤ ‖netSI r t z‖
    unfold forwardNet
    split <;> simp
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left b (by norm_num : (0:ℝ) < 2))
  rw [show carrierSI = chargeFactor * SI.light from rfl]
  field_simp
  ring

theorem offset_variation (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ) (sz : 1 ≤ SI.light*Λ)
    (pη : 0 < η) (large : meridianThreshold κ ρ ε η SI.light < d.l)
    (ht : t ∈ Icc 0 10) :
    (∫ z in Ioo (-SI.light) SI.light, ‖chargeShift r t z‖) <
      4 * (η * |linkedSI d ε Λ|) := by
  have b := offset_stock r sh pr he sg pl sz pη large ht
  have k := offset_stock r sh pr he sg pl sz pη large (show (0:ℝ) ∈ Icc 0 10 by simp)
  have j := integral_mono (μ:=volume.restrict (Ioo (-SI.light) SI.light))
    (shift_int r t).norm.restrict
    ((offsetNet_int r t).norm.restrict.add (offsetNet_int r 0).norm.restrict)
    (fun z => norm_sub_le (offsetNet r t z) (offsetNet r 0 z))
  simp only [Pi.add_apply] at j
  rw [integral_add (offsetNet_int r t).norm.restrict (offsetNet_int r 0).norm.restrict] at j
  exact j.trans_lt (by linarith)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
