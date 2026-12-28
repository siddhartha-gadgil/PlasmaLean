/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripHistory

/-! # Decay of the difference between two radiative launches -/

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


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

/-- Unabsorbed part of a unit pulse supplied at time zero. -/
def transmission (t : ℝ) (z v : Space) :=
  Real.exp (-(depth (fun s => m.rate s (z - t • v + s • v)) t))

theorem missing (b t : ℝ) (z v : Space) :
    m.intensity b t z v - m.intensity 0 t z v = b*m.transmission t z v := by
  unfold intensity beam along transmission
  ring

theorem transmission_bound {d t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (floor : ∀ s ∈ Icc (0:ℝ) 10, ∀ z, d ≤ m.rate s z) (z v : Space) :
    m.transmission t z v ∈ Ioc (0:ℝ) (Real.exp (-(d*t))) := by
  have c : Continuous (fun s => m.rate s (z-t • v+s • v)) :=
    m.ca.comp (show Continuous (fun s : ℝ => (s,z-t • v+s • v)) by fun_prop)
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht.1
    (intervalIntegrable_const (c:=d)) (c.intervalIntegrable _ _)
    (fun s hs => floor s ⟨hs.1,hs.2.trans ht.2⟩ _)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at h
  exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr (neg_le_neg h)⟩

theorem mean_gap {b d t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (p : 0 ≤ b)
    (floor : ∀ s ∈ Icc (0:ℝ) 10, ∀ z, d ≤ m.rate s z) (z : Space) :
    m.mean b t z - m.mean 0 t z ∈ Icc 0 (b*Real.exp (-(d*t))) := by
  unfold mean
  rw [← integral_sub (m.angular b t z) (m.angular 0 t z)]
  have i : Integrable (fun n => m.intensity b t z (velocity n) - m.intensity 0 t z (velocity n))
      isotropic := (m.angular b t z).sub (m.angular 0 t z)
  constructor
  · exact integral_nonneg fun n => by
      rw [missing]
      exact mul_nonneg p (Real.exp_pos _).le
  have a := integral_mono i (integrable_const (b*Real.exp (-(d*t)))) fun n => by
    rw [missing]
    exact mul_le_mul_of_nonneg_left (m.transmission_bound ht floor z _).2 p
  simpa using a

theorem continuous_mean (b : ℝ) : Continuous (Function.uncurry (m.mean b)) := by
  have c : Continuous (Function.uncurry (fun x : ℝ × Space =>
      fun n => m.intensity b x.1 x.2 (velocity n))) :=
    m.continuous_intensity b (continuous_snd.comp continuous_fst)
      (velocity_cont.comp continuous_snd) (continuous_fst.comp continuous_fst)
  have e := continuous_parametric_integral_of_continuous (μ:=isotropic) c isCompact_univ
  simp only [setIntegral_univ] at e
  exact e

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
