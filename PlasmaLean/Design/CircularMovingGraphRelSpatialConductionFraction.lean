/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLinkedSI

/-! # Arbitrarily small conduction relative to the linked winding current at fixed physical constants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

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

open scoped NNReal

variable {τ b h ρ Λ M δ : ℝ}

/-- Two different averages constrained by the same relative tolerance.
The first is over an interval of simultaneous cuts, the second over the
whole pulse at a fixed cut. Taking the absolute value before averaging
also controls signed current and its contribution to the displacement law. -/
structure Fraction (d : Device τ b) (h δ : ℝ) {c : ℝ}
    {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol) : Prop where
  instantaneous : ∀ t ∈ Icc (0:ℝ) 10, bandMean r h t < δ * |linkedSI d ε Λ|
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t ≤ u →
    (∫ a in t..u, signedMean r h a) = displacementMean r h t - displacementMean r h u
  through : ∀ T : Set ℝ, T.Countable → T ⊆ Icc (0:ℝ) 10 →
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ FrozenDisk r h T η ∧
      throughput r η / 10 < δ * |linkedSI d ε Λ|

/-- Simultaneous statement about launch and release. The denominator is
computed by `linkedSI_eq` from the actual SI winding field. -/
structure RelativeDesign (d : Device τ b) (h ε δ Λ : ℝ) : Prop where
  scale : 0 < Λ
  denominator : 0 < |linkedSI d ε Λ|
  disks : DiskBand d.v h (SI.light*Λ)
  inner : ∀ φ, |meridional ((SI.light*Λ) • torusMap d.v.R d.v.z)
    (magneticUnit ε • (d.v.field d.H ∘ Dilation.back (SI.light*Λ))) φ / permeability ε| ∈
      Ioo 0 (δ * |linkedSI d ε Λ|)
  release : ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
    Sample.Singular L rate →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol, Fraction d h δ r

theorem relative_design (d : Device τ b) (he : 0 < ε) (ph : 0 < h)
    (ready : Ready d.v d.W h Λ) (cb : CollarBound d.v M Λ)
    (db : DiskBand d.v h (SI.light*Λ)) (a : linked d.v d.H pulsePermeability ≠ 0)
    (low : τ < δ * |linked d.v d.H pulsePermeability|)
    (small : ratio ε M h (linked d.v d.H pulsePermeability) < δ) :
    RelativeDesign d h ε δ Λ := by
  have pd := mul_pos light_pos ready.1
  have p := abs_linkedSI_pos d he ready.1 a
  have s := mul_lt_mul_of_pos_right small p
  refine ⟨ready.1,p,db,?_,?_⟩
  · intro φ
    obtain ⟨u,z⟩ := (Amplitude.enclosed d.wall he pd d.inner d.outer).2 φ
    refine ⟨u,z.trans ?_⟩
    have k := div_pos pd (magnetic_positive he)
    rw [linkedSI,abs_mul,abs_of_pos k,mul_left_comm δ]
    exact mul_lt_mul_of_pos_left low k
  intro c x y P P₀ R N Q L C tol sensors rate sg r
  refine ⟨fun _ ht => (band_ratio r he sg ph ready.1 cb a ht).trans_lt s,
    fun _ ht _ hu le => band_balance r d.wall he ready ht hu le,?_⟩
  intro T ct sub
  obtain ⟨η,m,g,f,e⟩ := fixed_ratio r d.wall he sg ph ready cb db ct sub
  exact ⟨η,m,g,f,(e _ a).trans_lt s⟩

/-- Choose the device before the physical dilation, the currents' sampling
schedule and the perturbation tolerance. The large-amplitude choice is
allowed to depend on the fixed vacuum constants and target fraction.
The two reference pressures and the kinetic preparation are unchanged.
There is no upper bound here on field strength or ampere-turns. -/
theorem arbitrarily_small (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Rel.Kernel.Preparation) (h : ℝ), 0 < h ∧
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ A : ℝ,
      ∃ d : Device τ b, d.a = a ∧ CompleteWall d.a pulsePermeability b d.v d.H ∧
        A < d.l ∧ ∀ᶠ Λ : ℝ in atTop, RelativeDesign d h ε δ Λ := by
  obtain ⟨a,K,r,pr,choose⟩ := high_devices pt pb
  obtain ⟨h,ph,band⟩ := uniform_band pr
  refine ⟨a,h,ph,?_⟩
  intro ε δ he pδ A
  let M := twoFaceCost K
  let B := carrierSI * M * magneticUnit ε
  let T := max (τ / δ) (B / (δ*h))
  let k := 2*π*r*r / pulsePermeability
  have pk : 0 < k := by unfold k; have := pulsePermeability_pos; positivity
  obtain ⟨d,ea,full,sh,u⟩ := choose (max A (T/k))
  obtain ⟨big,g⟩ := max_lt_iff.mp u
  have b : T < |linked d.v d.H pulsePermeability| :=
    ((div_lt_iff₀ pk).mp g).trans_le ((mul_comm d.l k).le.trans (linked_amplitude d pr sh))
  obtain ⟨b₁,b₂⟩ := max_lt_iff.mp b
  have nz := abs_pos.mp ((div_pos pt pδ).trans b₁)
  have low := (div_lt_iff₀ pδ).mp b₁
  rw [mul_comm] at low
  have small : ratio ε M h (linked d.v d.H pulsePermeability) < δ := by
    rw [ratio,div_lt_iff₀ (mul_pos ph (abs_pos.mpr nz))]
    exact ((div_lt_iff₀ (mul_pos pδ ph)).mp b₂).trans_eq (by ring)
  refine ⟨d,ea,full,big,?_⟩
  filter_upwards [band d.wall sh] with Λ w
  exact relative_design d he ph w.1 w.2.1 w.2.2 nz low small

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
