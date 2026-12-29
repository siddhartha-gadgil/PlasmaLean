/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinExtrema

/-! # Necessary photon stock with little additional heating -/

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


namespace Device

open Bath.Burn.Rel.Einstein Grey

theorem cooling_ceiling (c : Rel.Control) {t : ℝ} (h : t ∈ Icc 0 10) : c.C t < 50 := by
  have w := (c.switch h).2
  unfold Rel.Control.power Rel.Control.heat Rel.Control.transfer at w
  linarith only [w,(c.radiation h).1,(c.s.transferred h).2.2.1,(c.s.counts h).1.1,
    (abs_le.mp (Grey.slope c h)).1]

variable {W : Set Space} {s : SI.System W} {a : Preparation} {c : ℝ} {x : Zone a c 1}
    {z : Space} {t m M T : ℝ} {D X H : ℝ → Space → ℝ}

/-- The derivative is unique also at the endpoints of the pulse. -/
theorem necessary (ht : t ∈ Icc (0:ℝ) 10) (law : WithReturn s x D X H t z) :
    gyroReading s t z - D t z ≤ H t z + x.control.C t := by
  have q := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 10) t ht
  have b := law.2.derivWithin q
  have p := (x.book.thermal t ht).derivWithin q
  rw [← (show x.thermal = thermalStock x.s x.fuel x.control.k from rfl)] at p
  dsimp only at b
  linarith only [b,p,law.1]

theorem BrightnessTest.required (b : BrightnessTest s x.control M t z)
    (ht : t ∈ Icc (0:ℝ) 10) (field : 20^2 ≤ ‖s.B t z‖^2)
    (law : WithReturn s x D X H t z) (cap : H t z ≤ 1)
    (read : D t z = T * brightnessReading s t z) :
    10 < T := by
  have low : 160 ≤ brightnessReading s t z := by
    rw [b.amplitude]
    exact (by norm_num : (160:ℝ) ≤ 0.4*20^2).trans
      (mul_le_mul (response_bounds x.control ht).1 field (by norm_num) (response_pos x.control ht).le)
  have v := b.range.1
  rw [brightnessPoint,lt_div_iff₀ b.positive] at v
  have n := necessary ht law
  rw [read] at n
  by_contra! y
  linarith only [n,v,low,cap,cooling_ceiling x.control ht,mul_le_mul_of_nonneg_right y b.positive.le]

/-- With a common band wide enough to supply 0.014 modes per
electron, the original heat cap forces a larger local stock than
the 0.1 keV launch surcharge. This is independent of the history
chosen for returning photons. -/
theorem BrightnessTest.stock_floor (b : BrightnessTest s x.control M t z)
    (ht : t ∈ Icc (0:ℝ) 10) (field : 20^2 ≤ ‖s.B t z‖^2)
    (law : WithReturn s x D X H t z) (cap : H t z ≤ 1)
    {S : ℝ → Measure ℝ} {l h : ℝ} (n : 0 ≤ l) (p : l < h) (wide : 0.014 ≤ modes l h)
    (shape : Band l h S)
    (read : D t z = returnPower (spectrum (s.B t z) S) (incident l h T)
      (SI.phase (s.u 2) t z)) :
    0.14 < stock (incident l h T) := by
  have w := b.required ht field law cap (read.trans (b.heating (shape.flat n _ T)))
  rw [incident_stock p.le]
  exact (by norm_num : (0.14:ℝ) ≤ 0.014*10).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos wide w (by norm_num) (modes_pos n p))

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
