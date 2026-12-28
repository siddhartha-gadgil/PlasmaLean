/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRegular

/-! # Initial thermal population inside any scaled protected cell -/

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


namespace Gross

def initial (A : Set Space) (i : PulseSpecies) :=
  volume.real A * (10^20 * launchShare i)

theorem initial_pos {A : Set Space} (p : 0 < volume.real A) (i : PulseSpecies) :
    0 < initial A i := by
  unfold initial
  exact mul_pos p (mul_pos (by positivity) (by cases i <;> norm_num [launchShare]))

def region (A : Set Space) (D : ℝ) := (fun z : Space => D • z) '' A

def population (g : Signals) (A : Set Space) (i : PulseSpecies) :=
  Cuts.mass A (g.count i) 0

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


theorem launch {A : Set Space} (pl : 0 < Λ) (ma : MeasurableSet A)
    (sub : region A (SI.light*Λ) ⊆ quietCore v (SI.light*Λ)) (i : PulseSpecies) :
    population r.input.state.signals (region A (SI.light*Λ)) i =
      (SI.light*Λ)^3 * initial A i := by
  have pd := mul_pos light_pos pl
  let D := SI.light*Λ
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have eq : r.input.state.signals.count i 0 =ᵐ[volume.restrict (region A D)]
      fun _ => 10^20*launchShare i := by
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (quiet x r pl z)] with y h
    have f : r.system.Fixed x z y := fun j => (h j).trans (phase_eq x j z)
    change (r.system.u (position i)).number 0 y = _
    rw [f.number,SI.System.launch_number,mul_one]
  rw [population,Cuts.mass,integral_congr_ae eq,setIntegral_const,smul_eq_mul,
    region,Dilation.scaled_region pd,Dilation.volume_scale pd ma,initial,mul_assoc]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
