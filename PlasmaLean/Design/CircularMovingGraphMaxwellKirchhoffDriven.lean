/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTriangle
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The even Maxwell propagator and longitudinal correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
open Vacuum
open scoped ContDiff

def cosPair (U V : State) (t : ℝ) :=
  ∫ ξ, (Real.cos (freq ξ * t):ℂ) * inner ℂ (fourier U ξ) (fourier V ξ)

variable {U V W : State} {g : ℝ → State}

theorem driven_pair (c : Continuous g) (V : State) (t : ℝ) :
    inner ℂ (forced 0 g t) V = ∫ s in (0:ℝ)..t, inner ℂ (free (t-s) (g s)) V := by
  rw [duhamel _ c,map_zero,zero_add,inner_time (g:=fun s => free (t-s) (g s)) (free_joint.comp₂
    (continuous_const.sub continuous_id) c)]

theorem driven_odd (c : Continuous g) (u : ∀ s, reverse (g s) = g s)
    (v : reverse V = -V) (d : Graph V W) (t : ℝ) :
    inner ℂ (forced 0 g t) V = ∫ s in (0:ℝ)..t, -signal (g s) W (t-s) := by
  rw [driven_pair c]
  apply intervalIntegral.integral_congr
  intro s _
  have j := reverse_pair (free (t-s) (g s)) V
  rw [reverse_free,u,v,inner_neg_right] at j
  have a := dual_odd (g s) d (t-s)
  rw [inner_sub_left,j] at a
  unfold signal
  linear_combination a/2

theorem driven_even (c : Continuous g) (u : ∀ s, reverse (g s) = g s)
    (v : reverse V = V)
    (d : ∀ᵐ ξ, fourier W ξ = symbol ξ (symbol ξ (fourier V ξ)) + (freq ξ)^2 • fourier V ξ)
    {t : ℝ} (p : 0 ≤ t) :
    inner ℂ (forced 0 g t) V = ∫ s in (0:ℝ)..t, cosPair (g s) V (t-s) +
      signal (∫ y in (0:ℝ)..s, g y) W (t-s) := by
  have a := triangle (signal_cont c W) p
  simp_rw [signal_time c] at a
  have b : Continuous (fun s => inner ℂ (free (t-s) (g s)) V) :=
    (free_joint.comp₂ (continuous_const.sub continuous_id) c).inner continuous_const
  have j (s) : cosPair (g s) V (t-s) = inner ℂ (free (t-s) (g s)) V -
      ∫ r in (0:ℝ)..(t-s), signal (g s) W r := by
    have l := reverse_pair (free (t-s) (g s)) V
    rw [reverse_free,u,v] at l
    have y := even_pair (g s) V W d (t-s)
    rw [l] at y
    unfold cosPair signal
    linear_combination -y
  have i : IntervalIntegrable (fun s => signal (∫ y in (0:ℝ)..s, g y) W (t-s)) volume 0 t := by
    have w : Continuous (fun s => ∫ y in (0:ℝ)..s, g y) :=
      continuous_iff_continuousAt.mpr (fun s => (intervalIntegral.integral_hasDerivAt_right
        (c.intervalIntegrable 0 s) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).continuousAt)
    exact ((signal_cont w W).comp (continuous_id.prodMk
      (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  simp_rw [j]
  rw [driven_pair c,intervalIntegral.integral_add ((b.intervalIntegrable 0 t).sub a.1) i,
    intervalIntegral.integral_sub (b.intervalIntegrable 0 t) a.1,a.2,sub_add_cancel]

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
