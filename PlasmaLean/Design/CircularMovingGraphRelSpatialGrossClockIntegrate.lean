/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockApprox

/-! # Positive one-time marginals on a common compact set -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


structure Held (K : Set (ℝ × Space)) (μ : Measure (ℝ × Space)) : Prop where
  finite : IsFiniteMeasure μ
  support : ∀ᵐ z ∂μ, z ∈ K

variable {μ ν : Measure (ℝ × Space)}

theorem Held.int (h : Held K μ) (c : IsCompact K)
    {f : ℝ × Space → ℝ} (u : Continuous f) : Integrable f μ := by
  let := h.finite
  obtain ⟨L,l⟩ := c.exists_bound_of_continuousOn u.continuousOn
  apply (integrable_const L).mono' u.aestronglyMeasurable
  filter_upwards [h.support] with z hz
  exact l z hz

def Held.evaluate (h : Held K μ) (c : IsCompact K) : Test →ₗ[ℝ] ℝ where
  toFun f := ∫ z, f z ∂μ
  map_add' f g := integral_add (h.int c f.continuous) (h.int c g.continuous)
  map_smul' r f := integral_const_mul r f

theorem Checks.all (h : Checks μ ν) (c : IsCompact K) (u : Held K μ) (v : Held K ν)
    (q : μ.real univ = ν.real univ) (f : Test) (g : Growing f) :
    ∫ z, f z ∂μ ≤ ∫ z, f z ∂ν := by
  let := u.finite
  let := v.finite
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn f.continuous.continuousOn
  let C := |B|+1
  have p : 0 < C := by unfold C; positivity
  let j z := min (max ((f z + C)/(2*C)) 0) 1
  have m : Growing j := fun x y e =>
    min_le_min (max_le_max (div_le_div_of_nonneg_right (add_le_add_left (g x y e) _)
      (by positivity)) le_rfl) le_rfl
  have r := h.continuous (f:=j) (by unfold j; fun_prop) m
    (fun _ => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩)
  have eq (σ : Measure (ℝ × Space)) (w : Held K σ) :
      ∫ z, j z ∂σ = ((∫ z, f z ∂σ) + σ.real univ * C)/(2*C) := by
    let := w.finite
    have k : j =ᵐ[σ] fun z => (f z + C)/(2*C) := by
      filter_upwards [w.support] with z hz
      have e := b z hz
      rw [Real.norm_eq_abs,abs_le] at e
      have l : B ≤ C := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      have a : 0 ≤ (f z + C)/(2*C) := div_nonneg (by linarith) (by positivity)
      have t : (f z + C)/(2*C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact (congrArg (fun v => min v 1) (max_eq_left a)).trans (min_eq_left t)
    rw [integral_congr_ae k,integral_div,integral_add (w.int c f.continuous) (integrable_const _),
      integral_const,smul_eq_mul]
  rwa [eq μ u,eq ν v,q,div_le_div_iff_of_pos_right (by positivity),
    add_le_add_iff_right] at r

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
