/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeasure

/-! # The thermal instrument recomputed from the dilated distribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {W : Set Space}

/-- Re-integrate all four distributions at fixed physical speed and mass. -/
def meter (k : ℝ) (s : SI.System W) : Thermal where
  ρ i := mean (s.u i).R (Cuts.part (pull k k⁻¹ (s.u i).f) (fun _ => 1))
  j i t x := SI.scale i • mean (s.u i).R
    (Cuts.transport (pull k k⁻¹ (s.u i).f) (SI.speed i) (fun _ => 1)) t x
  raw i := mean (s.u i).R
    (Cuts.part (pull k k⁻¹ (s.u i).f) (fun z => SI.mass i/2 * ‖SI.speed i z‖^2))

theorem weighted (k : ℝ) (u : Capped W) (h : Space → ℝ) :
    mean u.R (Cuts.part (pull k k⁻¹ u.f) h) = channel k k⁻¹ (u.moment h) := by
  funext t x
  rw [channel,Capped.moment,mean,mean,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Cuts.part,pull,smul_eq_mul]
  ring

theorem mass_channel (k : ℝ) (s : SI.System W) (i : Fin 4) :
    (meter k s).ρ i = channel k k⁻¹ (s.meter.ρ i) :=
  weighted k (s.u i) (fun _ => 1)

theorem raw_channel (k : ℝ) (s : SI.System W) (i : Fin 4) :
    (meter k s).raw i = channel k k⁻¹ (s.meter.raw i) := by
  simp only [meter,← s.velocity]
  exact weighted k (s.u i) _

theorem current_channel (k : ℝ) (s : SI.System W) (i : Fin 4) :
    (meter k s).j i = channel k k⁻¹ (s.meter.j i) := by
  funext t x
  simp only [meter,SI.System.meter,Capped.current,channel,← s.velocity]
  rw [smul_comm k⁻¹]
  congr 1
  rw [mean,mean,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Cuts.transport,pull,smul_eq_mul,smul_smul]
  rw [mul_left_comm]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
