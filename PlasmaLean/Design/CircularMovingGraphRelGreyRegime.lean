/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyTransport
public import PlasmaLean.Design.CircularMovingGraphRelGreyTrack

/-! # A positive solution near a prescribed grey source function -/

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


/-- Assumptions on the source function and its speed per unit optical
depth. Neither the intensity nor the net radiated power enters these
conditions. -/
structure Regime (m : Medium) (S : ℝ → ℝ) (R L : ℝ) : Prop where
  radius : 0 ≤ R
  range : ∀ t ∈ Icc (0:ℝ) 10, S t ∈ Ioc (0:ℝ) L
  positive : ∀ t ∈ Icc (0:ℝ) 10, ∀ z, 0 < m.rate t z
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ z, m.emission t z = m.rate t z * S t
  speed : ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 10, HasDerivAt S (g t) t ∧ ∀ z, |g t| ≤ m.rate t z * R

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L t : ℝ} (r : Regime m S R L)
include r

theorem beam_bound (ht : t ∈ Icc (0:ℝ) 10) (x v : Space) :
    0 < m.beam (S 0) x v t ∧ |m.beam (S 0) x v t-S t| ≤ R := by
  have e : Continuous (fun s : ℝ => (s,x+s • v)) := by fun_prop
  obtain ⟨g,d⟩ := r.speed
  refine ⟨Grey.positive (r.range 0 (by norm_num)).1 ht.1 ?_,
    track (a:=fun u => m.rate u (x+u • v)) (j:=fun u => m.emission u (x+u • v))
      (S':=g) (m.ca.comp e) (m.cj.comp e) r.radius (fun u h => r.balance u h _)
        (fun u h => (d u h).1) (fun u h => (d u h).2 _) ht⟩
  intro u hu
  have k : u ∈ Icc (0:ℝ) 10 := ⟨hu.1,hu.2.trans ht.2⟩
  rw [r.balance u k]
  exact (mul_pos (r.positive u k _) (r.range u k).1).le

theorem intensity_bound (ht : t ∈ Icc (0:ℝ) 10) (z v : Space) :
    0 < m.intensity (S 0) t z v ∧ |m.intensity (S 0) t z v - S t| ≤ R :=
  r.beam_bound ht _ _

theorem intensity_upper (ht : t ∈ Icc (0:ℝ) 10) (z v : Space) :
    ‖m.intensity (S 0) t z v‖ ≤ L+R := by
  obtain ⟨p,h⟩ := r.intensity_bound ht z v
  rw [Real.norm_eq_abs,abs_of_pos p]
  linarith only [(r.range t ht).2,(abs_le.mp h).2]

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
