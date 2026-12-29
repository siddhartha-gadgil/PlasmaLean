/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchSheet

/-! # Cancellation and magnitude of the physical sheet currents -/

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

open Conduction.PlanarResponse

def firstSheet (d : Device τ b) (a Λ φ : ℝ) : ℝ :=
  sheetCut a Λ d.Ψ d.i d.v.F d.v.G φ

def lastSheet (d : Device τ b) (a Λ ψ : ℝ) : ℝ :=
  sheetCut a Λ d.Ψ d.o d.v.G (d.H + d.v.correction.Y) ψ

def enclosedCurrent (d : Device τ b) (a Λ : ℝ) (B : Space → Space) (φ : ℝ) : ℝ :=
  meridional (size a Λ • torusMap d.v.R d.v.z) B φ / permeability Gyro.epsVac

structure DilutePeriods (d : Device τ b) (a Λ : ℝ) (B : Space → Space) : Prop where
  exterior : ZeroPeriod (size a Λ • torusMap d.v.S d.v.w) B
  enclosed : ∀ φ, d.enclosedCurrent a Λ B φ =
    LaunchSI.factor a Λ * (meridional (torusMap d.v.R d.v.z) d.v.G φ / pulsePermeability)
  bound : ∀ φ, |d.enclosedCurrent a Λ B φ| ∈ Ioo 0 (LaunchSI.factor a Λ * τ)
  signed : ∀ σ, Oriented d.Ψ d.i (torusMap d.v.R d.v.z) σ →
    ∀ φ, d.firstSheet a Λ φ = -σ * d.enclosedCurrent a Λ B φ
  magnitude : ∀ φ, |d.firstSheet a Λ φ| = |d.enclosedCurrent a Λ B φ|
  cancellation : ∀ φ ψ, d.firstSheet a Λ φ + d.lastSheet a Λ ψ = 0

theorem dilute_periods (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    d.DilutePeriods a Λ (d.launchField a Λ) := by
  have sp := size_pos ha pl
  have p : 0 < permeability Gyro.epsVac := by
    rw [← magnetic_match Gyro.eps_pos]
    exact mul_pos (pow_pos (magnetic_positive Gyro.eps_pos) 2) pulsePermeability_pos
  have per {J : AnglePoint → Space} {G : Space → Space}
      (h : ∀ z, d.v.field d.H (J z) = G (J z)) (φ : ℝ) :
      meridional (size a Λ • J) (d.launchField a Λ) φ / permeability Gyro.epsVac =
        LaunchSI.factor a Λ * (meridional J G φ / pulsePermeability) := by
    have k (A : AnglePoint →L[ℝ] Space) (z : AnglePoint) :
        (size a Λ • A) z = size a Λ • A z := rfl
    simp only [meridional,launchField,Pi.smul_apply,Dilation.back,Function.comp_apply,
      inv_smul_smul₀ sp.ne',h,fderiv_const_smul_field,k,real_inner_smul_left,
      real_inner_smul_right,intervalIntegral.integral_const_mul]
    rw [← mul_div_assoc,mul_div_right_comm (LaunchSI.factor a Λ),← current_multiplier ha]
    ring
  obtain ⟨u,v⟩ := Amplitude.traces d.wall
  have enc : ∀ φ, d.enclosedCurrent a Λ (d.launchField a Λ) φ =
      LaunchSI.factor a Λ * (meridional (torusMap d.v.R d.v.z) d.v.G φ / pulsePermeability) :=
    per u
  have f (q) : ContinuousAt d.v.F (torusMap d.v.R d.v.z q) :=
    d.v.coreVac.contDiffOn.continuousOn.continuousAt
      (d.v.coreVac.isOpen.mem_nhds (d.v.dom.inside (mem_range_self q)).1)
  have g (q) : ContinuousAt d.v.G (torusMap d.v.R d.v.z q) :=
    d.v.shellVac.contDiffOn.continuousOn.continuousAt
      (d.v.shellVac.isOpen.mem_nhds (d.v.dom.inside (mem_range_self q)).2)
  have j (q) : ContinuousAt d.v.G (torusMap d.v.S d.v.w q) :=
    d.v.shellVac.contDiffOn.continuousOn.continuousAt
      (d.v.shellVac.isOpen.mem_nhds (d.v.dom.outside (mem_range_self q)).1)
  have k (q) : ContinuousAt (d.H + d.v.correction.Y) (torusMap d.v.S d.v.w q) :=
    (d.field_continuous.add d.v.correction.cy.continuous).continuousAt
  have signed (σ) (o : Oriented d.Ψ d.i (torusMap d.v.R d.v.z) σ) (φ) :
      d.firstSheet a Λ φ = -σ * d.enclosedCurrent a Λ (d.launchField a Λ) φ := by
    rw [firstSheet,sheet_period ha Λ d.wall.reg d.v.dom.inner d.wall.first o f g,
      core_zero d.wall,enc]
    ring
  obtain ⟨σ,oi⟩ := oriented d.wall.reg d.i d.wall.first
  obtain ⟨ρ,oo⟩ := oriented d.wall.reg d.o d.wall.last
  refine ⟨?_,enc,?_,signed,?_,?_⟩
  · intro φ
    have e := per v φ
    rw [show meridional _ _ φ = 0 from d.outer φ,zero_div,mul_zero] at e
    exact (div_eq_zero_iff.mp e).resolve_right p.ne'
  · intro φ
    have q := factor_pos ha pl
    rw [enc,abs_mul,abs_of_pos q]
    exact ⟨mul_pos q (d.inner φ).1,mul_lt_mul_of_pos_left (d.inner φ).2 q⟩
  · intro φ
    rw [signed σ oi,abs_mul,abs_neg,oi.1,one_mul]
  intro φ ψ
  have h := signed_match d.wall oi oo φ ψ
  rw [signed σ oi,enc,lastSheet,sheet_period ha Λ d.wall.reg d.v.dom.outer d.wall.last oo j k,
    show meridional _ _ ψ = 0 from d.outer ψ]
  linear_combination -(LaunchSI.factor a Λ / pulsePermeability) * h

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
