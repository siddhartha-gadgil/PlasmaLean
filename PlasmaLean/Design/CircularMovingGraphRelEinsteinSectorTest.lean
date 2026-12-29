/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSector

/-! # A measured, causally isolated thermal test on the low-field sector -/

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

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}




open PhotonCost

/-- One common band based on the chosen *local* field cap. The low
edge uses the existing 2 T field floor. -/
def sectorCount := modes (lowEdge 4) (highEdge (5000^2))

theorem sector_count : sectorCount ∈ Ioc (0:ℝ) 0.036 := by
  have e := edges (m:=4) (M:=5000^2) (by norm_num) (by norm_num)
  exact ⟨modes_pos e.1.le e.2,Brightness.moderate (by norm_num) (by norm_num) le_rfl⟩

/-- The test imposes no radiation conditions outside the causal
neighborhood of the detector. It charges the full initial stock on
the outer tube, including any unused portion. -/
structure SectorTest (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (ρ : ℝ) (G : Space → ℝ) (m : Medium)
    (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (history : PulseHistory 10) : Prop where
  interior : 0 < volume (sector ρ Λ G)
  rays : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ sector ρ Λ G, ∀ v, ‖v‖ ≤ SI.light →
    m.intensity (Brightness.source x.control sectorCount 0) t z v =
      bandIntensity r.system x sectorCount t z v ∧
    ∀ u ∈ Icc (0:ℝ) t, z-(t-u) • v ∈ sectorPast ρ Λ G
  spectra : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ sectorPast ρ Λ G,
    G z = ‖r.system.B t z‖^2 ∧
    (∃ S, Fundamental (‖r.system.B t z‖^2) S) ∧
    ∀ {S}, Fundamental (‖r.system.B t z‖^2) S → Band (lowEdge 4) (highEdge (5000^2)) S
  controlled : Regime m (Brightness.source x.control sectorCount)
    (14*sectorCount^2) (21.1*sectorCount)
  measured :
    let q := Brightness.source x.control sectorCount 0
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (sectorPast ρ Λ G),
      gyroReading r.system t z = m.emission t z ∧
      m.rate t z = brightnessReading r.system t z / sectorCount ∧
      ∀ {S}, Fundamental (‖r.system.B t z‖^2) S →
        returnPower (spectrum (r.system.B t z) S)
          (Brightness.incidentField m q (lowEdge 4) (highEdge (5000^2)) t z)
          (SI.phase (r.system.u 2) t z) = m.returned q t z
  budget :
    let q := Brightness.source x.control sectorCount 0
    let cost := PhotonCost.debit (axisTube ρ Λ) (fun _ => q) (p.U 1)
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    ∃ paid : d.Funded Λ ρ q (p.U 1) lab history,
      FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
        (addDebit history cost paid.positive.le)
  balance :
    let q := Brightness.source x.control sectorCount 0
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (sector ρ Λ G),
      WithReturn r.system x (m.returned q) (fun s z => x.control.C s - m.loss q s z)
        (fun _ _ => 0) t z ∧
      stock (Brightness.incidentField m q (lowEdge 4) (highEdge (5000^2)) t z) =
        m.mean q t z
  transfers :
    let q := Brightness.source x.control sectorCount 0
    ∀ z ∈ sector ρ Λ G,
      Gyro.Split x (fun t => m.loss q t z) ∧ m.loss q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.returned q t z ∧ |m.loss q t z| ≤ 24.08*sectorCount ∧
        0.03 < x.control.B t + m.loss q t z ∧ 7.94 < x.control.C t - m.loss q t z ∧
        (∫ n, m.exchange q t z (Grey.velocity n) ∂isotropic) = m.loss q t z


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
