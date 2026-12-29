/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMPrice

/-! # Consequences for certified device amplitudes, independent of current -/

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




open Brightness

theorem analytic_floor (h : KAMCost.Certified d.l)
    (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    {z : Space} (hz : z ∈ axisTube ρ Λ) :
    3.9e17 < Real.sqrt (G z) ∧ (3.9e17)^2 < Conduction.peak d Gyro.epsVac ρ := by
  have w := magnetic_positive Gyro.eps_pos
  have g : 3.9e17 < Real.sqrt (G z) := by
    rw [env.onTube z hz,Real.sqrt_sq (norm_nonneg _),norm_smul,Real.norm_of_nonneg w.le]
    exact (h.floor d.wall.pressure.1).2.trans
      (mul_lt_mul_of_pos_left (env.cone.outer.lower z hz) w)
  refine ⟨g,lt_of_lt_of_le ?_ (env.extrema hz).2⟩
  exact (Real.lt_sqrt (by norm_num)).mp g

/-- The stock here is exactly the equilibrium-matched seed in the
inverse-frequency group. The lower bound is not a statement about
arbitrary spectral distributions. -/
theorem analytic_price (h : KAMCost.Certified d.l)
    (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G) (ctrl : Rel.Control)
    {z : Space} (hz : z ∈ axisTube ρ Λ) :
    1.7e41 < Tint.seed ctrl (loadFactor d Gyro.epsVac ρ) (fun y => Real.sqrt (G y)) z := by
  apply Hue.costly (lt_of_lt_of_le (by norm_num) env.bounds.1) env.bounds.2.1
    (analytic_floor h env hz).1.le _ ctrl
  rw [Real.sq_sqrt (le_trans (by norm_num) (env.lower z))]
  exact (env.extrema hz).2

/-- On that branch, the calibrated kinetic-energy window is wholly
below the photon cost on each fundamental line. -/
theorem analytic_recoil
    {r : MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 Gyro.epsVac
      (MeteredRun d.v d.H x y Gyro.epsVac P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    (rec : d.Record p o draw E₀ B₀ Z F r)
    (h : KAMCost.Certified d.l)
    (tube : MagneticTube d ρ Λ) (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube ρ Λ) :
    3.9e17 < ‖r.system.B t z‖ ∧
    ∀ {S}, Fundamental (‖r.system.B t z‖^2) S → ∀ k ∈ Ioo (0:ℝ) 55,
      (∀ᵐ ν ∂S k, 2.8e10 < quantum ν) ∧
      ¬ ∀ᵐ ν ∂S k, affordable_transition k ν := by
  have j := tube.high r Gyro.eps_pos (h.floor d.wall.pressure.1).2
    rec.protected_core.undisturbed t ht z hz
  have g : 8e8 ≤ ‖r.system.B t z‖ := by linarith only [j]
  have a := pow_le_pow_left₀ (by norm_num) g 2
  have w : 0 < ‖r.system.B t z‖^2 := lt_of_lt_of_le (by norm_num) a
  refine ⟨j,fun {S} s k hk => ⟨?_,s.no_transition a hk⟩⟩
  filter_upwards [(s.band w ⟨le_rfl,le_rfl⟩).support k hk] with ν hν
  have q := quantum_floor hν.1
  rw [Real.sqrt_sq (norm_nonneg _)] at q
  linarith only [j,q]


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
