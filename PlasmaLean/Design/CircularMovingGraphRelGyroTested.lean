/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroTube
public import PlasmaLean.Design.CircularMovingGraphRelGyroBall
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossFamily

/-! # The same measured run has small gross crossings and fails a transparent loss test -/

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


variable {tol : ℝ}

variable {τ b c : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

variable {ρ A t f₀ : ℝ}

variable {σ η frac joules : ℝ}

/-- Joint test on an individual realization. The loss benchmark takes
the full emitted power and permits arbitrary nonnegative replacement
exhaust. It keeps the previously proved charged history unchanged. -/
structure Tested (d : Device τ b) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s
      (fun i z => α i/z^3) d.W C Λ tol)
    (ρ σ η frac joules : ℝ) : Prop where
  inner : Gross.Limited x (torusMap ((SI.light*Λ) • d.pair.R) ((SI.light*Λ) • d.pair.z))
    (Gross.region (core d.pair.R d.pair.z) (SI.light*Λ)) r.input.state.signals frac joules
  outer : Gross.Limited x (torusMap ((SI.light*Λ) • d.pair.S) ((SI.light*Λ) • d.pair.w))
    (Gross.region (core d.pair.S d.pair.w) (SI.light*Λ)) r.input.state.signals frac joules
  risk₁ : Gross.Exposure r.input.state.signals r.phase
    (Gross.region (core d.pair.R d.pair.z) (SI.light*Λ)) frac
  risk₂ : Gross.Exposure r.input.state.signals r.phase
    (Gross.region (core d.pair.S d.pair.w) (SI.light*Λ)) frac
  mean : ∀ t ∈ Icc (0:ℝ) 10,
    4.45 * ((3/2)*fieldCost τ Gyro.epsVac ρ/η)^2 <
      (∫ z in axisBall ρ Λ, gyroReading r.system t z) / volume.real (axisBall ρ Λ)
  volume_pos : 0 < volume (axisTube σ Λ)
  transparent : ∀ X : Space → ℝ → ℝ,
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict (axisTube σ Λ),
      0 ≤ X z t ∧ Gyro.Balance x (fun s => gyroReading r.system s z) (X z) (fun _ => 0) t

theorem Record.tested (rec : d.Record p o draw E₀ B₀ Z F r)
    {κ : ℝ≥0} {w : ℝ} (u : MagneticBall d ρ Λ) (tube : MagneticTube d σ Λ)
    (pt : 0 < τ) (pη : 0 < η) (large : threshold τ Gyro.epsVac η w ρ κ < d.l)
    (target : 2 < magneticUnit Gyro.epsVac * (d.l/2))
    (g : d.GrossSize x frac joules Λ) (e : d.ExitSize frac Λ) :
    d.Tested r ρ σ η frac joules := by
  obtain ⟨g₁,g₂⟩ := rec.gross_limited g
  obtain ⟨e₁,e₂⟩ := rec.exposure e
  refine ⟨g₁,g₂,e₁,e₂,fun _ h => rec.gyro_cost u pt Gyro.eps_pos pη large h,
    tube.positive,?_⟩
  intro X law
  apply rec.gyro_obstruction tube Gyro.eps_pos (by norm_num) target
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num) (fun _ _ => 1) X (fun _ _ => 0)
  filter_upwards [law] with t ht
  filter_upwards [ht] with z hz
  exact ⟨le_rfl,hz.1,by norm_num,by simpa only [one_mul] using hz.2⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
