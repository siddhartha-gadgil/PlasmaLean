/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionDisk
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDevice

/-! # Meridional conduction and displacement for the full metered family -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The time-dependent Ampère balance separates particle conduction and
electric displacement. Nothing here sets either term individually to zero
throughout the full plasma. -/
structure SectionControl (h M : ℝ) : Prop where
  actual : ∀ t ∈ Icc (0:ℝ) 10,
    ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), charge r η t = coulombs r t η
  instant : ∀ t ∈ Icc (0:ℝ) 10, (∫ η, ‖amperes r t η‖) ≤
    cap ε P N L * (M * (SI.light*Λ)^2)
  common : ∀ T : Set ℝ, T.Countable → T ⊆ Icc (0:ℝ) 10 →
    ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), GoodCut r T η ∧ FrozenDisk r h T η
  selection : ∀ T : Set ℝ, T.Countable → T ⊆ Icc (0:ℝ) 10 →
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ FrozenDisk r h T η ∧
      throughput r η ≤ (5 * cap ε P N L * M / h) * (SI.light*Λ)
  exceptional : ∀ k : ℝ, 0 < k → ∃ bad : Set ℝ, MeasurableSet bad ∧
    bad ⊆ band h (SI.light*Λ) ∧ volume.real bad ≤ 10 * cap ε P N L * M / k ∧
    ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ) \ bad),
      throughput r η < k * (SI.light*Λ)^2 ∧
      ∀ t ∈ Icc (0:ℝ) 10, ‖charge r η t‖ < k * (SI.light*Λ)^2

theorem controls (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) {h M : ℝ} (ph : 0 < h) (ready : Ready v W h Λ)
    (cb : CollarBound v M Λ) (db : DiskBand v h (SI.light*Λ)) :
    SectionControl r h M where
  actual _ ht := charge_eq_flux r w he ready ht
  instant _ ht := amperes_bound r he ready.1 cb ht
  common _ ct sub := (good_cuts r w he ready ct sub).and (frozen_disks r w he ready.1 db ct sub)
  selection _ ct sub := protected_cut r w he ph ready cb db ct sub
  exceptional _ pk := exceptional_cuts r he ready.1 cb pk h

end Conduction

open Conduction

/-- One reference half-width and one geometric constant are chosen before
the operating point, cap parameters, measurement strategy and solution.
The half-planes at offsets in the band contain core disks of radius h·cΛ
and area π(h·cΛ)². Each choice of countably many reading times admits a
single cut with an O(cΛ) bound on whole-pulse absolute conduction. -/
theorem Device.conduction {τ b : ℝ} (d : Device τ b) :
    ∃ h M : ℝ, 0 < h ∧ 0 < M ∧ ∀ᶠ Λ : ℝ in atTop,
      0 < Λ ∧ DiskBand d.v h (SI.light*Λ) ∧
      volume.real (disk h (SI.light*Λ)) = π * ((SI.light*Λ)*h)^2 ∧
      ∀ {c ε : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
        {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
        0 < ε → ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
          SectionControl r h M := by
  obtain ⟨h,M,ph,pM,z⟩ := disk_band d.wall
  refine ⟨h,M,ph,pM,?_⟩
  filter_upwards [z] with Λ a
  obtain ⟨ready,cb,db⟩ := a
  refine ⟨ready.1,db,disk_area ph (mul_pos light_pos ready.1),?_⟩
  intro c ε x y P P₀ R N Q L C tol s rate he r
  exact controls r d.wall he ph ready cb db

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
