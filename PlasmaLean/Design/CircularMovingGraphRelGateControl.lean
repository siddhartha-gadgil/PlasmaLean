/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateWithdrawal
public import PlasmaLean.Design.CircularMovingGraphRelGateWindows
public import PlasmaLean.Design.CircularMovingGraphRelReactionFastBounds

/-! # Matched fast alpha, radiative and electron pressure controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

open Kernel.Local.Reaction (Parameters lossU birthU)

/-- Input measurements for the three controlled transfers. -/
structure Sensors where
  w : Window
  v : Window
  band : w.AlphaBand
  shared : w.M = v.M
  le : ∀ x, w.χ x ≤ v.χ x

namespace Sensors

/-- A common phase ceiling and an arbitrary sufficiently large outer radius. -/
def radial (M : ℝ) (p : 0 ≤ M) (R : ℝ) (h : Collision.A + 7000 ≤ R) : Sensors where
  w := Window.fast M p
  v := Window.outer M p R
  band x a := Ioo_subset_Icc_self (Window.fast_band M p x a)
  shared := rfl
  le := Window.fast_le_outer M p R h

variable (s : Sensors) (b : Calibrated) (P : Parameters)

include b in
theorem fast_le (u : Cell) : s.w.number 4 u ≤ s.v.number 4 u :=
  s.w.number_mono s.v b s.shared s.le 4 u

def limit := 4251 * P.rate + 200

theorem limit_ge : 200 ≤ limit P := by
  unfold limit
  linarith [P.nonneg.2.2.2]

theorem request_le (u : Cell) : s.w.Pc b P u ≤ limit P :=
  (s.w.Pc_bound b P s.band u).2.trans (by unfold limit; linarith)

def coldPower := s.v.withdrawal b (s.w.Pc_reg b P s.band) (limit_ge P) (s.request_le b P)

def theta := s.v.gate b

def alphaRate := s.w.three b (s.theta b) (by norm_num : (0:ℝ) ≤ 4)
  (s.v.gate_cap b s.w (s.fast_le b))

def coldRate := s.v.coldRate b (by norm_num : (0:ℝ) < 0.6) (s.theta b) (s.coldPower b P)

def hotRate := s.v.hotRate b (by norm_num : (0:ℝ) < 0.6) (s.theta b) (s.w.heating s.band)

def gain (t : ℝ) (u : Cell) :=
  (s.alphaRate b).gain t u + ((s.coldRate b P).gain t u + (s.hotRate b).gain t u)

/-- All three constants are fixed before either clipping scale. -/
def shift := (3:ℝ) + (limit P / (0.6*1) + 105000 / (0.6*0.3))
def growth := 3*4 * Window.ceiling b.ash +
  (limit P / 1 * Window.ceiling b.low + 105000 / 0.3 * Window.ceiling b.high)
def reach := max (restEnergy Bosch.A + 100)
  (max (restEnergy Bosch.electron + 24) (restEnergy Bosch.electron + 55))

def term (e : ℝ) : SourceTerm (charges e) (shift P) (growth b P) reach (s.gain b P) :=
  s.w.triple b e s.v (s.alphaRate b) (s.coldRate b P) (s.hotRate b)

theorem growth_nonneg : 0 ≤ growth b P := by
  have j := limit_ge P
  have v {m c : ℝ} (h : Profile m c) : 0 ≤ Window.ceiling h :=
    (h.window.nonneg 0).trans (Window.major h 0)
  have a := v b.ash
  have k := v b.low
  have r := v b.high
  have i : 0 ≤ limit P := by linarith
  unfold growth
  positivity

end Sensors

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
