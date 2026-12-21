/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.TrappedBirthBand
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A locally finite Maxwellian birth measure on regular launch sets -/

@[expose] public section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory Contract Metric

open PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn
open scoped ENNReal

noncomputable section

def thermalWeight (B : Space → Space) (m T : ℝ) (b : GCBirth) : ℝ :=
  ‖B b.1‖ * Real.exp (-(hamiltonian m b.2.2 B b.1 b.2.1)/T)

def thermalMeasure (B : Space → Space) (m T : ℝ) : Measure GCBirth :=
  volume.withDensity (fun b => ENNReal.ofReal (thermalWeight B m T b))

variable {B : Space → Space} {m T : ℝ} {S : Set GCBirth} {b : GCBirth}

theorem thermalWeight_continuousAt (m T : ℝ) (h : ContinuousAt B b.1) :
    ContinuousAt (thermalWeight B m T) b := by
  have cb : ContinuousAt (fun x : GCBirth => B x.1) b := h.comp continuousAt_fst
  unfold thermalWeight hamiltonian
  fun_prop

theorem thermalMeasure_finite (m T : ℝ) (hs : IsCompact S)
    (cb : ∀ x ∈ S, ContinuousAt B x.1) : thermalMeasure B m T S ≠ ⊤ := by
  have c : ContinuousOn (thermalWeight B m T) S :=
    fun x hx => (thermalWeight_continuousAt m T (b := x) (cb x hx)).continuousWithinAt
  obtain ⟨K,hK⟩ := hs.exists_bound_of_continuousOn c
  rw [thermalMeasure,withDensity_apply _ hs.measurableSet]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (g := fun _ => ENNReal.ofReal K)
    hs.measurableSet (fun x hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hK x hx))))
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.measure_lt_top.ne

theorem thermalMeasure_pos (m T : ℝ) (cb : ContinuousAt B b.1) (ne : B b.1 ≠ 0)
    (h : S ∈ 𝓝 b) : 0 < thermalMeasure B m T S := by
  have p : 0 < thermalWeight B m T b := mul_pos (norm_pos_iff.mpr ne) (Real.exp_pos _)
  let k := thermalWeight B m T b / 2
  have c := thermalWeight_continuousAt m T (b := b) cb
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem h
    (c.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self p))))
  refine lt_of_lt_of_le ?_ (measure_mono (sub.trans inter_subset_left))
  rw [thermalMeasure,withDensity_apply _ measurableSet_ball]
  refine lt_of_lt_of_le ?_ (setLIntegral_mono' (f := fun _ => ENNReal.ofReal k)
    measurableSet_ball (fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt (sub hx).2)))
  rw [setLIntegral_const]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos p)).ne'
    (isOpen_ball.measure_ne_zero volume ⟨_,mem_ball_self hr⟩)

theorem thermalMeasure_ball (m T : ℝ) {r : ℝ} (hr : 0 < r)
    (cb : ContinuousAt B b.1) (ne : B b.1 ≠ 0) :
    0 < thermalMeasure B m T (ball b r) :=
  thermalMeasure_pos m T cb ne (ball_mem_nhds b hr)

end
end PlasmaLean.Circular
