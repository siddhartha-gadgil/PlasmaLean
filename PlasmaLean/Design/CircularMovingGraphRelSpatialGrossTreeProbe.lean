/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeTally

/-! # Continuous finite-response functionals on path space -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}

/-- Bounded continuous probes, Lipschitz in the velocity argument. -/
structure Probe where
  test : Event × Space → ℝ
  bound : ℝ
  scale : ℝ
  continuous : Continuous test
  b0 : 0 ≤ bound
  l0 : 0 ≤ scale
  bounded : ∀ z, ‖test z‖ ≤ bound
  speed : ∀ z v w, ‖test (z,v) - test (z,w)‖ ≤ scale * ‖v-w‖

variable {F : Probe} {s r : ℝ}

def secant (s : ℝ) (X : ℝ → Space) (t : ℝ) := s⁻¹ • (X (t+s) - X t)

def run (F : Probe) (s : ℝ) (u : Code) (t : ℝ) :=
  F.test ((t,path u t),secant s (path u) t)

def constantSpeed (F : Probe) (v : Space) (u : Code) (t : ℝ) :=
  F.test ((t,path u t),v)

def cost (F : Probe) (s : ℝ) (u : Code) :=
  ∫ t in beginAt u..endAt u, run F s u t

def frozen (F : Probe) (v : Space) (u : Code) :=
  ∫ t in beginAt u..endAt u, constantSpeed F v u t

theorem run_cont (F : Probe) (s : ℝ) : Continuous (Function.uncurry (run F s)) := by
  have m : Continuous (fun z : Code × ℝ => path z.1 z.2) := eval_cont.comp continuous_swap
  have j : Continuous (fun z : Code × ℝ => path z.1 (z.2+s)) :=
    eval_cont.comp ((continuous_snd.add continuous_const).prodMk continuous_fst)
  exact F.continuous.comp ((continuous_snd.prodMk m).prodMk
    ((continuous_const (y:=s⁻¹)).smul (j.sub m)))

theorem constant_cont (F : Probe) (v : Space) :
    Continuous (Function.uncurry (constantSpeed F v)) := by
  have m : Continuous (fun z : Code × ℝ => path z.1 z.2) := eval_cont.comp continuous_swap
  exact F.continuous.comp ((continuous_snd.prodMk m).prodMk continuous_const)

theorem cost_cont_aux {f : Code → ℝ → ℝ} (m : Continuous (Function.uncurry f)) :
    Continuous (fun u => ∫ t in beginAt u..endAt u, f u t) := by
  have n (u : Code) (s r : ℝ) : IntervalIntegrable (f u) volume s r :=
    (m.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have q {d : Code → ℝ} (k : Continuous d) :
      Continuous (fun u => ∫ t in (0:ℝ)..d u, f u t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous m k
  have u := (q (d:=endAt) continuous_snd.snd.fst).sub
    (q (d:=beginAt) continuous_snd.fst)
  refine u.congr fun z => ?_
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (n z _ _) (n z _ _)).symm

theorem cost_cont (F : Probe) (s : ℝ) : Continuous (cost F s) := cost_cont_aux (run_cont F s)

theorem frozen_cont (F : Probe) (v : Space) : Continuous (frozen F v) :=
  cost_cont_aux (constant_cont F v)

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
