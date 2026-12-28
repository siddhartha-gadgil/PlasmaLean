/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeIntegral

/-! # Explicit time, amplitude and volume thresholds for a local test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D A W : Set Space} {M R E η l : ℝ} {g : Space → ℝ}
  {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- The mean force budget is smaller than the interior virial target
on an explicit time window. -/
theorem virial_window (o : IsOpen W) (b : Balance W 10 M ρ S J) {a y C : ℝ}
    (ha : a ∈ Icc (0:ℝ) 10) (hy : y ∈ Icc (0:ℝ) 10) (ay : a < y)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ W)
    (n : ∀ x, 0 ≤ g x) (p : 0 < ∫ x in D, g x)
    (e : (∫ x, g x) ≤ 2 * (∫ x in D, g x))
    (h : l = 2 * (2+(y-a)) * M/(y-a) + 3) (pc : 0 ≤ C)
    (rate : ∀ t ∈ Icc a y, ∀ w ∈ Icc a y,
      ‖testFlux g J w - testFlux g J t‖ ≤ C * |w-t|) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ y ∧
      v-u = min ((y-a)/2) ((∫ x in D, g x)/(2*(C+1))) ∧
      ∀ t ∈ Ioo u v, testFlux g J t < (l-2)*(∫ x in D, g x) := by
  have i : IntervalIntegrable (testFlux g J) volume a y := by
    apply (b.weak g c k s).1.mono_set
    rw [uIcc_of_le b.duration]
    exact uIcc_subset_Icc ha hy
  refine rate_window ay p pc i ?_ rate
  have r := sub_pos.mpr ay
  apply (upper o b ha hy ay c k s n).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e b.pos)
    (show 0 ≤ 2+(y-a) by positivity)).trans_eq
  rw [h,add_sub_cancel_right]
  field_simp

/-- A virial shortfall of two detector masses forces at least one mass
of error from exceptional points if the good-point allowance costs at
most one mass. The two bounds are explicit. -/
theorem threshold {G H F : ℝ} (h : 0 ≤ H)
    (r : 0 ≤ R) (e : 0 ≤ E) (p : 0 < η) (lη : η ≤ G/(1+H*E))
    (f : F < (l-2)*G) (a : G*l ≤ F + H*(E*η) + volume.real A * R) :
    ENNReal.ofReal (G/(R+1)) ≤ volume A := by
  have u := (le_div_iff₀ (by positivity : 0 < 1+H*E)).mp lη
  apply ENNReal.ofReal_le_of_le_toReal
  rw [div_le_iff₀ (by positivity)]
  change G ≤ volume.real A * (R+1)
  linarith only [measureReal_nonneg (μ:=volume) (s:=A),a,f,u,p]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
