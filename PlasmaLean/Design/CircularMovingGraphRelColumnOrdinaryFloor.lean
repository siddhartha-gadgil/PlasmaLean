/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierMajor

/-! # Ordinary weights in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

variable {ε η R T M L : ℝ} {v : ℝ → ℝ} {U : ℝ → Y → ℝ}

def radialPrice (R : ℝ) := FrontPair.flat 0 R + FrontPair.singular 0 R

theorem radialPrice_nonneg (p : 0 < R) : 0 ≤ radialPrice R :=
  add_nonneg (FrontPair.flat_pos le_rfl _) (FrontPair.singular_pos le_rfl p.le)

theorem profile_price (p : 0 < R) (w : Variation.Weight ε v) (e : 0 < ε) (b : ε ≤ 1) :
    FrontPair.Weight ε R 0 (radialPrice R * (1+log (1/ε))) (fun x => v ‖x‖) := by
  have g := log_nonneg ((one_le_div e).mpr b)
  have f := FrontPair.flat_pos (L:=0) le_rfl R
  have s := FrontPair.singular_pos (L:=0) le_rfl p.le
  rcases w with rfl|rfl
  · have j := FrontPair.weight_inverse e b (L:=0) le_rfl p.le le_rfl
    exact ⟨j.meas,j.pos,j.move,j.finite,j.estimate.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left f) (by positivity))⟩
  have j := FrontPair.weight_unit ε 0 p.le
  exact ⟨j.meas,j.pos,j.move,j.finite,j.estimate.trans
    ((le_add_of_nonneg_right s).trans (le_mul_of_one_le_right (add_nonneg f s) (by linarith)))⟩

def tailAt (R : ℝ) (v : ℝ → ℝ) :=
  (ball (0 : Space) R).indicator (FrontPair.tail 0 (fun p => v ‖p‖))

def ordinaryFloor (R η : ℝ) (v : ℝ → ℝ) (x : Y × Y) :=
  (beta x.1.1 * tailAt R v x.1.2) * FrontPair.J η (x.2-x.1)

theorem floor_price (p : 0 < R) (w : Variation.Weight ε v) (h : 0 < η)
    (q : η ≤ ε) (b : ε ≤ 1) :
    Integrable (ordinaryFloor R η v) ∧
      (∫ x, ordinaryFloor R η v x) ≤ (∫ z, beta z) * radialPrice R * (1+log (1/ε)) := by
  have c := profile_price p w (h.trans_le q) b
  have i : Integrable (tailAt R v) := c.finite.integrable_indicator measurableSet_ball
  have a := measurePreserving_prod_sub (volume : Measure Y) (volume : Measure Y)
  have u := beta_integrable.mul_prod i
  obtain ⟨j,g⟩ := FrontPair.J_one h
  refine ⟨a.integrable_comp_of_integrable (u.mul_prod j),?_⟩
  rw [Measure.volume_eq_prod]
  refine (a.integral_comp (MeasurableEquiv.shearSubRight Y).measurableEmbedding
    (fun z => (beta z.1.1 * tailAt R v z.1.2) * FrontPair.J η z.2)).le.trans ?_
  rw [integral_prod_mul (fun z : Y => beta z.1 * tailAt R v z.2) (FrontPair.J η),g,mul_one,Measure.volume_eq_prod,integral_prod_mul,
    tailAt,integral_indicator measurableSet_ball,mul_assoc]
  exact mul_le_mul_of_nonneg_left c.estimate (integral_nonneg fun z => (beta_pos z).le)

theorem open_kernel (p : 0 < η) : Variation.KernelAt η (FrontPair.J η) :=
  ⟨FrontPair.J_meas _,(FrontPair.J_one p).1,FrontPair.J_pos _,fun y h =>
    indicator_of_notMem (by simpa using h.le : y ∉ ball (0:Y) η)
      (fun _ => (volume.real (ball (0:Y) η))⁻¹)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
