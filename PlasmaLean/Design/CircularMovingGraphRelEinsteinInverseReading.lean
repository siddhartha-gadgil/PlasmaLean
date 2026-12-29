/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseOverlap

/-! # Inverse-frequency return from the measured radial phase law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Hue

open Dipole Kernel

def rate (c : Control) (t : ℝ) := (3*coefficient epsVac + 5*gross c t)/mass

theorem mean_shape (p : Profile mass 55) :
    (∫ v, 3 + 5*properSq mass (shellK mass v) ∂p.law) =
      3 + 5*p.mean (properSq mass) := by
  rw [← p.mean_eq (fun k => 3+5*properSq mass k)]
  have a (x) : p.density x * (3+5*properSq mass (shellK mass x)) =
      3*p.density x + 5*(p.density x * properSq mass (shellK mass x)) := by ring
  unfold Profile.mean
  simp_rw [a]
  rw [integral_add (p.window.integrable.const_mul 3) ((proper_integrable p).const_mul 5),
    integral_const_mul,integral_const_mul,p.unit,mul_one]

variable {L H b k t : ℝ} {μ : Measure ℝ} {pr : Preparation} {c : ℝ}

theorem core (x : Zone pr c 1) (h : t ∈ Icc 0 10) (a : Observer μ)
    (p : 0 < b) (l : L ≤ b*lowEdge 1) (u : b*highEdge 1 ≤ H) (A : ℝ) :
    returnPower (physical μ b) (shade L H A) (Gross.phase x 2 t) =
      A*b*rate x.control t := by
  rw [returnPower,Gross.phase_eq x 2 h,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change (10^20*(1:ℝ)) * (∫ v, heating mass (physical μ b) (shade L H A) (shellK mass v)
    ∂(x.control.profile h).law) / 10^20 = _
  have e : (fun v => heating mass (physical μ b) (shade L H A) (shellK mass v)) =ᵐ[
      (x.control.profile h).law] (fun v => A*b*coefficient epsVac/mass *
        (3 + 5*properSq mass (shellK mass v))) :=
    (active_window _).mono fun _ hv => single a p l u A hv
  rw [integral_congr_ae e,integral_const_mul,mean_shape,rate,gross_eq _ h,Gyro.emission]
  ring

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
