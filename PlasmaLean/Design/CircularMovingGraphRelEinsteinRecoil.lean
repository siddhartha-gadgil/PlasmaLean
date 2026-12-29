/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinPhoton

/-! # Band and per-particle recoil tests on amplitude-tuned runs -/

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




variable {κ : ℝ≥0} {η h U σ : ℝ}

/-- A diagnostic of the classical extrapolation. The threshold for
absolute current control in this family is so conservative that the
cold cyclotron quantum exceeds the rest energy by a large factor. -/
theorem tuned_extreme (a : GyroScenarios d h U η ρ σ)
    (pρ : 0 < ρ) (ph : 0 < h) (pe : η ∈ Ioc (0:ℝ) 1)
    (large : threshold τ Gyro.epsVac η h ρ κ < d.l) :
    2.5e15 < magneticUnit Gyro.epsVac * (d.l/2) ∧
      5e5*critical < magneticUnit Gyro.epsVac * (d.l/2) := by
  have j := a.tuned_floor pρ ph pe.1 large
  have k := pos_of_mul_pos_right (lt_trans (by norm_num) j) pe.1.le
  have g := j.trans_le (mul_le_of_le_one_left k.le pe.2)
  exact ⟨g,by linarith only [critical_range.2,g]⟩

/-- This holds for the physical tube for each time, down to the
level of every electron kinetic energy in the calibrated window.
No incident radiation law or assumption about opacity enters. -/
theorem Record.recoil (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d σ Λ) (he : 0 < ε)
    (target : 2.5e15 < magneticUnit ε * (d.l/2))
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube σ Λ) :
    2.5e15 < ‖r.system.B t z‖ ∧
    ∀ {S}, Fundamental (‖r.system.B t z‖^2) S → ∀ k ∈ Ioo (0:ℝ) 55,
      (∀ᵐ ν ∂S k, 1.8e8 < quantum ν) ∧
      ¬ ∀ᵐ ν ∂S k, affordable_transition k ν := by
  have j := tube.high r he target rec.protected_core.undisturbed t ht z hz
  have g : 8e8 ≤ ‖r.system.B t z‖ := by linarith only [j]
  have a := pow_le_pow_left₀ (by norm_num) g 2
  have w : 0 < ‖r.system.B t z‖^2 := lt_of_lt_of_le (by norm_num) a
  refine ⟨j,fun {S} s k hk => ⟨?_,s.no_transition a hk⟩⟩
  filter_upwards [(s.band w ⟨le_rfl,le_rfl⟩).support k hk] with ν hν
  have q := quantum_floor hν.1
  rw [Real.sqrt_sq (norm_nonneg _)] at q
  linarith only [j,q]

theorem tuned_recoil
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : GyroScenarios d h U η ρ σ)
    (pρ : 0 < ρ) (ph : 0 < h) (pe : η ∈ Ioc (0:ℝ) 1)
    (large : threshold τ Gyro.epsVac η h ρ κ < d.l)
    (tube : MagneticTube d σ Λ)
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube σ Λ) :
    2.5e15 < ‖r.system.B t z‖ ∧
    ∀ {S}, Fundamental (‖r.system.B t z‖^2) S → ∀ k ∈ Ioo (0:ℝ) 55,
      (∀ᵐ ν ∂S k, 1.8e8 < quantum ν) ∧
      ¬ ∀ᵐ ν ∂S k, affordable_transition k ν :=
  rec.recoil tube Gyro.eps_pos (tuned_extreme a pρ ph pe large).1 ht hz


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
