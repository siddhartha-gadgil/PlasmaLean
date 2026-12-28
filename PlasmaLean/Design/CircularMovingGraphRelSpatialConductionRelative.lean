/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionBand

/-! # Absolute charge bounds relative to the physical winding on every metered run -/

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


end Conduction

namespace Device
open Conduction

variable {τ b : ℝ} (d : Device τ b)

def windingAmp (ε Λ : ℝ) (i : Fin d.n) :=
  (SI.light*Λ) / magneticUnit ε * d.amps i

theorem windingAmp_eq {ε Λ : ℝ} (he : 0 < ε) (pl : 0 < Λ) (i : Fin d.n) :
    (∫ p in closedBall (0 : DiskPoint) ((SI.light*Λ)*d.ρ),
      ((d.mount i).dilate (mul_pos light_pos pl)).density
        ((SI.light*Λ)*d.ρ) (d.windingAmp ε Λ i) p) = d.windingAmp ε Λ i :=
  (Amplitude.family d.family he pl).1 i

theorem winding_nonzero : ∃ i, d.amps i ≠ 0 := by
  obtain ⟨i,a⟩ := Function.ne_iff.mp
    (Amplitude.family d.family (one_pos : (0:ℝ) < 1) (one_pos : (0:ℝ) < 1)).2.1
  refine ⟨i,fun e => a ?_⟩
  simp [e]

variable {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

/-- Relative to every nonzero winding, the spatial mean and a single
fixed cut's whole-pulse mean obey the same bound. The spatial mean is
over absolute currents. The signed mean obeys the displacement law. -/
structure RelativeControl (h M : ℝ)
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol) : Prop where
  instantaneous : ∀ t ∈ Icc (0:ℝ) 10, ∀ i : Fin d.n, d.amps i ≠ 0 →
    bandMean r h t ≤ ratio ε M h (d.amps i) * |d.windingAmp ε Λ i|
  signed : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t ≤ u →
    (∫ a in t..u, signedMean r h a) = displacementMean r h t - displacementMean r h u
  through : ∀ T : Set ℝ, T.Countable → T ⊆ Icc (0:ℝ) 10 →
    ∃ η ∈ Conduction.band h (SI.light*Λ), GoodCut r T η ∧ FrozenDisk r h T η ∧
      ∀ i : Fin d.n, d.amps i ≠ 0 → throughput r η / 10 ≤
        ratio ε M h (d.amps i) * |d.windingAmp ε Λ i|

/-- The reference geometry and coil currents enter the bound through
`M / (h * |amps i|)`. The factor is independent of the final dilation.
A small ratio at fixed physical constants requires this factor to be
small or a stronger estimate exploiting cancellation. -/
theorem conduction_ratio :
    ∃ h M : ℝ, 0 < h ∧ 0 < M ∧ (∃ i, d.amps i ≠ 0) ∧
      ∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧ DiskBand d.v h (SI.light*Λ) ∧
      ∀ {c ε : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
        {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ},
        0 < ε → (∀ i, 0 ≤ α i) →
        ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
          d.RelativeControl h M r := by
  obtain ⟨h,M,ph,pM,z⟩ := disk_band d.wall
  refine ⟨h,M,ph,pM,d.winding_nonzero,?_⟩
  filter_upwards [z] with Λ a
  obtain ⟨ready,cb,db⟩ := a
  refine ⟨ready.1,db,?_⟩
  intro c ε x y P P₀ R N Q L C tol s α he pos r
  have sg := (SheetRun.cube_rates pos rfl L).2.2
  refine ⟨fun _ ht _ a => band_ratio r he sg ph ready.1 cb a ht,
    fun _ ht _ hu le => band_balance r d.wall he ready ht hu le,?_⟩
  intro T ct sub
  obtain ⟨η,m,g,f,e⟩ := fixed_ratio r d.wall he sg ph ready cb db ct sub
  exact ⟨η,m,g,f,fun i a => e (d.amps i) a⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
