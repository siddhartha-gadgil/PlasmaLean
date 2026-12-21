/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleJacobian
public import PlasmaLean.Design.CircularBundleInjective

/-! # The winding current and its magnetic field in conductor coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric
namespace Mount

variable (m : Mount) (μ ρ I : ℝ)

def density (p : DiskPoint) := (I / diskMass m.R ρ) / (m.R + p 0)

def current (p : DiskPoint) (t : ℝ) :=
  m.density ρ I p • ((-sin t) • m.u + cos t • m.v)

theorem weighted (p : DiskPoint) (t : ℝ) :
    (m.R + p 0) • m.current ρ I p t = m.density ρ I p • deriv (m.path p) t := by
  rw [path,bundlePath,ring_deriv,current,smul_comm]

theorem winding_cut {ρ : ℝ} (hp : 0 < ρ) (h : ρ < m.R) :
    (∫ p in closedBall (0 : DiskPoint) ρ, m.density ρ I p) = I :=
  disk_cut hp h I

theorem winding_weak {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ p in closedBall (0 : DiskPoint) ρ, ∫ t in (0:ℝ)..2*π,
      (m.R + p 0) * fderiv ℝ φ (m.path p t) (m.current ρ I p t)) = 0 := by
  have e (p : DiskPoint) (t : ℝ) :
      (m.R + p 0) * fderiv ℝ φ (m.path p t) (m.current ρ I p t) =
        m.density ρ I p * fderiv ℝ φ (m.path p t) (deriv (m.path p) t) := by
    simpa only [map_smul,smul_eq_mul] using
      congrArg (fderiv ℝ φ (m.path p t)) (m.weighted ρ I p t)
  simp only [e,intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (show (I • diskMean m.R ρ (fun p => ∫ t in (0:ℝ)..2*π,
        fderiv ℝ φ (m.path p t) (deriv (m.path p) t))) = (0 : ℝ) from
      bundle_weak m.y m.u m.v (cross m.u m.v) m.R ρ I hφ)
  exact disk_current m.R ρ I (fun p => ∫ t in (0:ℝ)..2*π,
        fderiv ℝ φ (m.path p t) (deriv (m.path p) t))

def winding (x : Space) :=
  ∫ p in closedBall (0 : DiskPoint) ρ, (μ/(4*π)) • ∫ t in (0:ℝ)..2*π,
    (m.R + p 0) • (‖x - m.path p t‖ ^ 3)⁻¹ • cross (m.current ρ I p t) (x - m.path p t)

theorem winding_field :
    m.winding μ ρ I = fun x => I • diskMean m.R ρ (fun p => m.field μ p x) := by
  funext x
  rw [← disk_current]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro p _
  change _ = m.density ρ I p • ((μ*1/(4*π)) • ∫ t in (0:ℝ)..2*π, filamentKernel (m.path p) t x)
  rw [mul_one,smul_comm (m.density ρ I p),← intervalIntegral.integral_smul]
  apply congrArg (fun z : Space => (μ/(4*π)) • z)
  apply intervalIntegral.integral_congr
  intro t _
  simp only [filamentKernel]
  rw [smul_comm (m.R + p 0),smul_comm (m.density ρ I p)]
  congr 1
  simpa only [← crossBilinear_apply,map_smul,smul_apply] using
    congrArg (fun v => cross v (x - m.path p t)) (m.weighted ρ I p t)

end Mount

end PlasmaLean.Circular.CoilControl
