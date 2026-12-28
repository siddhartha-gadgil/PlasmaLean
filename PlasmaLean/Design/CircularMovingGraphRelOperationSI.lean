/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationMeter
public import PlasmaLean.Design.CircularMovingGraphRelSpatialThermal
public import PlasmaLean.Design.CircularMovingGraphCutSITest

/-! # SI rate fields and the six local counts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open PlasmaLean.Contract

/-- The normalized phase evaluated at a position given in metres. -/
def restore (u : ℝ → Space → Cell) (t : ℝ) (x : Space) := u t (SI.light⁻¹ • x)

/-- Number density of all fast helium nuclei, including those outside the slowing window. -/
def fast (u : ℝ → Space → Cell) (t : ℝ) (x : Space) := 10^20 * rawCount (restore u t x) 4

/-- Energy rates in watts per cubic metre. -/
def power (f : Cell → ℝ) (u : ℝ → Space → Cell) (t : ℝ) (x : Space) :=
  (10^20 * Fusion.keV) * f (restore u t x)

/-- Calibrated power counts one event at 17589 keV. Physical mass energy is separate. -/
def powers (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) : SI.Powers where
  release t x := 10^20 * Fusion.fusionEnergy * events b P (restore u t x)
  alpha := power (deposit b) u
  rad := power (radiation b) u
  sink := power (lossK b P) u + power (extracted b P) u

def input {W : Set Space} (s : SI.System W) (b : Calibrated) (P : Parameters)
    (u : ℝ → Space → Cell) : SI.Input W := ⟨s,powers b P u,fast u⟩

variable {W : Set Space} {s : SI.System W} {u : ℝ → Space → Cell}
  {b : Calibrated} {P : Parameters} (d : Spatial.Thermal s b P u)

theorem matches_integral {R : ℝ} {i : Fin 6} {g : Species.Momentum → ℝ} {f : Space → ℝ}
    (m : Spatial.Matches R i g f) : (∫ p, f p ∂PhaseMoment.cap R) = ∫ p, g (i,p) := by
  rw [PhaseMoment.cap,← integral_indicator measurableSet_ball]
  exact integral_congr_ae (m.mono fun _ e => e.symm)

include d

theorem number (i : Fin 4) (t : ℝ) (x : Space) :
    (s.u i).number t x = 10^20 * rawCount (u t (SI.light⁻¹ • x)) i.castSucc.castSucc := by
  have h := matches_integral (d.density i t x)
  rw [integral_const_mul] at h
  simpa only [GraphMetric.Cuts.Capped.number,GraphMetric.Cuts.Capped.moment,
    PhaseMoment.mean,part,one_mul,rawCount] using h

theorem source (i : Fin 4) (t : ℝ) (x : Space) :
    s.source i t x = 10^20 * ∫ p, rawLaw b P (restore u t x) (i.castSucc.castSucc,p) := by
  rw [SI.System.source,PhaseMoment.mean,matches_integral (d.source i t x),integral_const_mul]
  rfl

theorem born (i : Fin 4) (t : ℝ) (x : Space) :
    s.born i t x = 10^20 * Fusion.keV * kinetic b P (restore u t x) i.castSucc.castSucc := by
  rw [SI.System.born,PhaseMoment.mean,PhaseMoment.cap,← integral_indicator measurableSet_ball,
    kinetic,← integral_const_mul]
  have e : SI.rest i = masses i.castSucc.castSucc := by fin_cases i <;> rfl
  apply integral_congr_ae
  filter_upwards [d.source i t x] with p h
  have q : SI.kinetic i p = Fusion.keV * shellK (masses i.castSucc.castSucc) p := by
    rw [SI.kinetic,e]
    rfl
  change _ = 10^20 * Fusion.keV * (rawLaw b P (u t (SI.light⁻¹ • x)) _ * _)
  by_cases a : p ∈ ball (0:Space) (s.u i).R
  · rw [indicator_of_mem a] at h ⊢
    rw [part,q,← h]
    ring
  rw [indicator_of_notMem a] at h ⊢
  rw [mul_assoc,mul_left_comm Fusion.keV,← mul_assoc _ _ (shellK _ p)]
  linear_combination -Fusion.keV * shellK (masses i.castSucc.castSucc) p * h

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
