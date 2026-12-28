/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyKinetic

/-! # A source function proportional to the electron kinetic energy -/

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


variable (c : Rel.Control) {F : Space → ℝ} {b M t : ℝ}

/-- A modelling postulate for grey emission and absorption, including
a coefficient b for the energy assigned to the photon modes. The
local source function S is b times the kinetic energy per electron.
This does not infer opacity from a nonthermal distribution. -/
def source (b t : ℝ) := b*c.k t

def medium (p : 0 < b) (cf : Continuous F) : Medium where
  emission t z := Gyro.gross c (clip t) * F z
  rate t z := (Gyro.gross c (clip t) * F z) / source c b (clip t)
  cj := ((clipped_gross c).comp continuous_fst).mul (cf.comp continuous_snd)
  ca := by
    have j : Continuous (fun w : ℝ × Space => Gyro.gross c (clip w.1) * F w.2) :=
      ((clipped_gross c).comp continuous_fst).mul (cf.comp continuous_snd)
    refine j.div (continuous_const.mul ((clipped_k c).comp continuous_fst)) ?_
    intro x
    have u := (kinetic c (clip_mem x.1)).1
    exact (mul_pos p (show 0 < c.k (clip x.1) by linarith only [u])).ne'

variable (p : 0 < b) (cf : Continuous F) (lo : ∀ z, 4 ≤ F z) (hi : ∀ z, F z ≤ M)

theorem emitted (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (medium c p cf).emission t z = Gyro.gross c t * F z := by
  simp only [medium,clip_id h]

theorem rate (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (medium c p cf).rate t z = Gyro.gross c t * F z / (b*c.k t) := by
  simp only [medium,source,clip_id h]

include lo in
theorem lower (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    1/(2*b) ≤ (medium c p cf).rate t z := by
  have k := kinetic c h
  have g := Gyro.gross_bounds c h
  have v : 0 < c.k t := by linarith only [k.1]
  have j := mul_le_mul g.1 (lo z) (by norm_num) (show 0 ≤ Gyro.gross c t by linarith only [g.1])
  rw [rate c p cf h]
  field_simp
  linarith only [k.2,j]

include lo hi in
theorem upper (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    (medium c p cf).rate t z ≤ M/b := by
  have k := kinetic c h
  have g := Gyro.gross_bounds c h
  have v : 0 < c.k t := by linarith only [k.1]
  have f : 0 ≤ F z := le_trans (by norm_num) (lo _)
  rw [rate c p cf h]
  field_simp
  exact mul_le_mul (by linarith only [k.1,g.2]) (hi _) f v.le

include lo in
theorem regime :
    Regime (medium c p cf) (source c b) (52*b^2) (32*b) := by
  refine ⟨by positivity,?_,?_,?_,⟨fun t => b*(c.slope*c.G t),?_⟩⟩
  · intro t ht
    have k := kinetic c ht
    unfold source
    rw [mul_comm 32]
    exact ⟨mul_pos p (by linarith only [k.1]),
      mul_le_mul_of_nonneg_left (by linarith only [k.2]) p.le⟩
  · exact fun t ht z => lt_of_lt_of_le (by positivity) (lower c p cf lo ht z)
  · intro t ht z
    rw [rate c p cf ht,emitted c p cf ht,source,div_mul_cancel₀ _ (mul_pos p
      (show 0 < c.k t by linarith only [(kinetic c ht).1])).ne']
  · intro t ht
    refine ⟨(c.dk ht).const_mul b,?_⟩
    intro z
    rw [abs_mul,abs_of_pos p]
    calc
      _ ≤ b*26 := mul_le_mul_of_nonneg_left (slope c ht) p.le
      _ = 1/(2*b)*(52*b^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lower c p cf lo ht z) (by positivity)

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
