/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionEstimate

/-! # Uniform time dilation of material and vacuum maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

/-- Run a motion at constant time factor `a`. The material coordinates
and the spatial regions are unchanged at corresponding times. -/
def dilate (a : ℝ) (R : ℝ → Space ≃ₜ Space) : ℝ → Space ≃ₜ Space :=
  fun t => R (a*t)

/-- All three motions use the same clock. -/
def Paths.dilate (m : Paths) (a : ℝ) : Paths :=
  ⟨Evolution.dilate a m.inner,Evolution.dilate a m.shell,Evolution.dilate a m.gap⟩

variable {R : ℝ → Space ≃ₜ Space} {a : ℝ}

theorem Regular.dilate (c : Regular R) (a : ℝ) : Regular (Evolution.dilate a R) :=
  c.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

theorem velocity_dilate (a t : ℝ) (R : ℝ → Space ≃ₜ Space) :
    Material.velocity (dilate a R) t = a • Material.velocity R (a*t) := by
  ext x : 1
  exact deriv_comp_mul_left a (fun s => R s x) t

theorem acceleration_dilate (a t : ℝ) (R : ℝ → Space ≃ₜ Space) :
    acceleration (dilate a R) t = a^2 • acceleration R (a*t) := by
  ext x : 1
  unfold acceleration
  simp_rw [velocity_dilate,Pi.smul_apply]
  exact (deriv_const_smul_field a (fun s => Material.velocity R (a*s) x)).trans
    (by rw [deriv_comp_mul_left a (fun s => Material.velocity R s x),smul_smul,sq])

theorem spatialVelocity_dilate (a t : ℝ) (R : ℝ → Space ≃ₜ Space) :
    spatialVelocity (dilate a R) t = a • spatialVelocity R (a*t) := by
  rw [spatialVelocity,velocity_dilate]
  rfl

theorem spatialAcceleration_dilate (a t : ℝ) (R : ℝ → Space ≃ₜ Space) :
    spatialAcceleration (dilate a R) t = a^2 • spatialAcceleration R (a*t) := by
  rw [spatialAcceleration,acceleration_dilate]
  rfl

theorem Fdot_dilate (a t : ℝ) (R : ℝ → Space ≃ₜ Space) (x : Space) :
    Fdot (dilate a R) t x = a • Fdot R (a*t) x :=
  deriv_comp_mul_left a (fun s => Material.F R s x) t

theorem Jdot_dilate (a t : ℝ) (R : ℝ → Space ≃ₜ Space) (x : Space) :
    Jdot (dilate a R) t x = a * Jdot R (a*t) x :=
  deriv_comp_mul_left a (fun s => Material.J R s x) t

theorem Paths.dilate_mul (m : Paths) (a b : ℝ) :
    (m.dilate a).dilate b = m.dilate (a*b) := by
  unfold Paths.dilate Evolution.dilate
  simp only [mul_assoc]

theorem Paths.dilate_one (m : Paths) : m.dilate 1 = m := by
  unfold Paths.dilate Evolution.dilate
  simp only [one_mul]

theorem MotionOn.dilate (h : MotionOn v W m I) {I' : Set ℝ}
    (a : ℝ) (i : MapsTo (fun t => a*t) I' I) :
    MotionOn v W (m.dilate a) I' :=
  ⟨h.inner.dilate a,h.shell.dilate a,h.gap.dilate a,
    fun _ ht => h.corePos _ (i ht),fun _ ht => h.shellPos _ (i ht),
    fun _ ht => h.chart _ (i ht),fun _ ht => h.coreImage _ (i ht),
    fun _ ht => h.shellImage _ (i ht)⟩

theorem Launch.dilate (h : Launch m) (a : ℝ) : Launch (m.dilate a) := by
  simpa only [Launch,Paths.dilate,Evolution.dilate,mul_zero] using h

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
