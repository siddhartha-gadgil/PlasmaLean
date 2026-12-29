/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteTemperature
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeter

/-! # Densities and temperatures at every reading on the longer clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {W A O E B : Set Space} {k L : ℝ} {U : ℝ → Set Space}
    {s : SI.System W} {h : PulseHistory 10}

theorem profile (k : ℝ) (s : SI.System W) (t : ℝ) (i : PulseSpecies) :
    (meter k s).profile t i = moment k (s.meter.profile (t/k) i) := by
  simp only [Thermal.profile,moment,mass_channel,raw_channel,current_channel,channel]
  congr 1 <;> funext x
  · simp only [smul_eq_mul,mul_div_assoc]
  · rw [smul_comm]
  simp only [smul_eq_mul,mul_left_comm]

def cuts (k : ℝ) (U : ℝ → Set Space) (r : ℝ) := region k (U r)

/-- Dilation preserves the resolution in volume coordinates. -/
def Profiles (k L : ℝ) (s : SI.System W) (U : ℝ → Set Space)
    (w : PulseHistory (k*10)) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) (k*10), ∀ i,
  let m := (meter k s).profile t i
  let D := annulus (cuts k U) L r
  ((w.volume r).species i).density t = m.density D ∧
    ((w.volume r).species i).temperature t = m.temperature D

theorem annulus_meas (n : Nested A O E B U) {L : ℝ} (pl : 0 < L) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    MeasurableSet (annulus U L r) := by
  have a : 0 ≤ resolution L := by unfold resolution; positivity
  exact (n.reg _ ⟨le_min zero_le_one (add_nonneg hr.1 a),min_le_left _ _⟩).op.measurableSet.diff
    (n.reg _ ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ a).trans hr.2)⟩).op.measurableSet

theorem profiles (p : 0 < k) (n : Nested A O E B U) (pl : 0 < L)
    (o : ProfileReadout h U L s.meter.profile) : Profiles k L s U (history k h) := by
  intro r hr t ht i m D
  have a : MeasurableSet (annulus U L r) := annulus_meas n pl hr
  have w := clock_time p ht
  change ((h.volume r).species i).density (t/k) / k =
      ((meter k s).profile t i).density (region k (annulus U L r)) ∧
    ((h.volume r).species i).temperature (t/k) =
      ((meter k s).profile t i).temperature (region k (annulus U L r))
  rw [profile,density p a,temperature p a,o.temperature r hr _ w i,o.density r hr _ w i]
  exact ⟨rfl,rfl⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
