/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyMedium

/-! # The net photon debit and the remaining exhaust on a controlled cell -/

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


variable {F : Space → ℝ} {b M t : ℝ} (c : Rel.Control)
    (p : 0 < b) (cf : Continuous F) (lo : ∀ z, 4 ≤ F z) (hi : ∀ z, F z ≤ M)

include lo hi in
theorem debit (h : t ∈ Icc (0:ℝ) 10) (z : Space) :
    |(medium c p cf).loss (source c b 0) t z| ≤ 52*M*b := by
  calc
    _ ≤ _ := (regime c p cf lo).loss_bound h z
    _ ≤ M/b * (52*b^2) := mul_le_mul_of_nonneg_right (upper c p cf lo hi h z) (by positivity)
    _ = 52*M*b := by field_simp

theorem free_free (h : t ∈ Icc (0:ℝ) 10) : 0.9 < c.B t := by
  have j : 0 ≤ c.s.burn t := (c.readout h).events.1
  have k := (kinetic c h).1
  have v : 3 ≤ Real.sqrt (2*c.k t/3) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [k]
  have w : 1 ≤ 1+2*c.s.burn t := by linarith only [j]
  unfold Rel.Control.B
  refine lt_of_lt_of_le (b:=(5.35/160.2176634)*10*0.9*1*3) (by norm_num) ?_
  have a := c.density.1
  gcongr

/-- A single mode coefficient works for a given field cap, uniformly
over all calibrated controls. Both the initial photon energy and the
absolute net transfer can be required to be arbitrarily small. -/
theorem small {a e M : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ 32*b < a ∧ 52*M*b < e := by
  have f : Continuous (fun b : ℝ => 32*b) := by fun_prop
  have g : Continuous (fun b : ℝ => 52*M*b) := by fun_prop
  have z : ∀ᶠ b : ℝ in 𝓝 0, 32*b < a ∧ 52*M*b < e :=
    (f.continuousAt.eventually (gt_mem_nhds (by simpa using ha))).and
      (g.continuousAt.eventually (gt_mem_nhds (by simpa using he)))
  exact eventually_mem_nhdsWithin.and (z.filter_mono nhdsWithin_le_nhds)

variable {a : Preparation} {u N : ℝ} (x : Zone a u N)

include lo hi in
theorem budget (cost : 52*M*b ≤ 0.1) (z : Space) :
    let m := medium x.control p cf
    let L := fun t => m.loss (source x.control b 0) t z
    Gyro.Split x L ∧ ∀ t ∈ Icc (0:ℝ) 10,
      0.8 < x.control.B t + L t ∧ 8.71 < x.control.C t - L t := by
  intro m L
  have l (t : ℝ) (h : t ∈ Icc (0:ℝ) 10) : |L t| ≤ 0.1 :=
    (debit x.control p cf lo hi h z).trans cost
  refine ⟨Gyro.rebook x ((regime x.control p cf lo).loss_cont z) ?_,?_⟩
  · intro t h
    linarith only [(abs_le.mp (l t h)).2,Gyro.cooling_floor x.control h]
  intro t h
  exact ⟨by linarith only [(abs_le.mp (l t h)).1,free_free x.control h],
    by linarith only [(abs_le.mp (l t h)).2,Gyro.cooling_floor x.control h]⟩

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
