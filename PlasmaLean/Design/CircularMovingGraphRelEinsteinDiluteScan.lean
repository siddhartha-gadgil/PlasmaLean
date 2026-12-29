/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteTiming

/-! # Simultaneous sharp-edged scans in metres, amperes and seconds -/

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
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI

open Conduction
open scoped Interval

variable {H h δ : ℝ} {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors}
  {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ}
  {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ}

/-- A bound on signed meridional conduction averaged over a physical
interval with sharp endpoints, relative to the physical winding alone.
The integral law holds even on narrower intervals. On individual planes
the time balance is asserted almost everywhere in the offset for each
pair of times. There is no bound on the absolute current before averaging. -/
structure DiluteScan (d : Device τ b) (a : ℝ)
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ) (H h δ : ℝ) : Prop where
  scale : 0 < a
  positive : 0 < Λ
  aperture : 0 < h
  denominator : 0 < |d.physicalLinked a Λ|
  winding : d.physicalLinked a Λ = toroidalPeriod
    (volumeField (permeability Gyro.epsVac) (d.physicalCurrent (size_pos scale positive)))
    (size a Λ • d.v.S) (size a Λ • d.v.w) 0 / permeability Gyro.epsVac
  integrable : ∀ t ∈ Icc 0 (a^2*10),
    Integrable (physicalPlane r t) ∧ Integrable (displacementPlane r t)
  all : ∀ l u, |l| ≤ size a Λ*H → |u| ≤ size a Λ*H → 2*(size a Λ*h) ≤ u-l →
    ∀ t ∈ Icc 0 (a^2*10), |physicalMean r l u t| < δ * |d.physicalLinked a Λ|
  centered : ∀ v ∈ Icc (size a Λ*h) (size a Λ*H),
    ∀ t ∈ Icc 0 (a^2*10), |physicalMean r (-v) v t| < δ * |d.physicalLinked a Λ|
  balance : ∀ l u, -(size a Λ*H) ≤ l → u ≤ size a Λ*H →
    ∀ t ∈ Icc 0 (a^2*10), ∀ w ∈ Icc 0 (a^2*10), t ≤ w →
    IntervalIntegrable (physicalMean r l u) volume t w ∧
      (∫ s in t..w, physicalMean r l u s) =
        displacementAverage r l u t - displacementAverage r l u w
  planes : ∀ t ∈ Icc 0 (a^2*10), ∀ w ∈ Icc 0 (a^2*10), t ≤ w →
    ∀ᵐ η ∂volume.restrict (Ioo (-(size a Λ*H)) (size a Λ*H)),
      IntervalIntegrable (fun s => physicalPlane r s η) volume t w ∧
      (∫ s in t..w, physicalPlane r s η) =
        displacementPlane r t η - displacementPlane r w η

theorem dilute_scan (ha : 0 < a) (ph : 0 < h) (q : Relaxation.Aperture.Scan r H h δ) :
    d.DiluteScan a r H h δ := by
  have p := q.ready.1
  have v := size_pos ha p
  have f (l : ℝ) (hl : |l| ≤ size a Λ*H) : |l / size a Λ| ≤ H := by
    rw [abs_div,abs_of_pos v,div_le_iff₀ v,mul_comm]
    exact hl
  have m (l u : ℝ) (hl : |l| ≤ size a Λ*H) (hu : |u| ≤ size a Λ*H)
      (w : 2*(size a Λ*h) ≤ u-l) (t : ℝ) (ht : t ∈ Icc 0 (a^2*10)) :
      |physicalMean r l u t| < δ * |d.physicalLinked a Λ| := by
    have b : 2*h ≤ u / size a Λ - l / size a Λ := by
      rw [← sub_div,le_div_iff₀ v,mul_assoc,mul_comm h]
      exact w
    have h := q.all _ _ (f _ hl) (f _ hu) b _ (dilute_time ha ht)
    have e := physical_endpoint r ha (l / size a Λ) (u / size a Λ) t
    rw [mul_div_cancel₀ _ v.ne',mul_div_cancel₀ _ v.ne'] at e
    rw [e,(d.linked_scaling ha Λ).1,abs_mul,abs_mul,abs_of_pos (pow_pos ha 2),
      mul_left_comm δ]
    exact mul_lt_mul_of_pos_left h (pow_pos ha 2)
  refine ⟨ha,p,ph,d.linked_pos ha p,d.linked_winding ha p,fun _ ht =>
    physical_plane_int r ha p ht,m,?_,fun _ _ l u _ t _ w =>
    ScanSI.mean_balance r ha q.ready l u t w,fun _ t _ w =>
    ScanSI.plane_balance r ha q.ready t w⟩
  intro z hz
  have z₀ := (mul_pos v ph).trans_le hz.1
  have b : |z| ≤ size a Λ*H := by rw [abs_of_pos z₀]; exact hz.2
  exact m (-z) z (by rwa [abs_neg]) b (by linarith [hz.1])

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
