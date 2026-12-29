/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSource

/-! # Measured scalar moments of one species -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M Q t : ℝ} {i : Fin 6}

/-- A fixed scalar component test in normalized coordinates. -/
def sample (i : Fin 6) (h : Space → ℝ) (u : Cell) :=
  ∫ p, u (i,p) * h p

def moment (i : Fin 6) (a h : Space → ℝ) (u : ℝ → Space → Cell) (t : ℝ) :=
  ∫ x, a x * sample i h (u t x)

theorem placed (f : Species.Momentum → ℝ) (i : Fin 6) (h : Space → ℝ) :
    (∫ y, f y * place i h y ∂Species.μ) = ∫ p, f (i,p) * h p := by
  rw [← place_integral i (fun p => f (i,p) * h p)]
  apply integral_congr_ae
  filter_upwards with y
  rcases y with ⟨j,p⟩
  by_cases k : j = i <;> simp [place,k]

theorem sample_cont (i : Fin 6) (c : Continuous h) (k : HasCompactSupport h) :
    Continuous (sample i h) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c
  have p : 0 ≤ C := (norm_nonneg _).trans (b 0)
  have l : ∀ y, ‖place i h y‖ ≤ C := by
    intro y
    unfold place
    split
    · exact b _
    simpa using p
  have e : sample i h = integralTest (place i h) := funext fun u => (placed u i h).symm
  rw [e]
  exact (integralTest_lip (place_meas c.measurable i) p l).continuous

theorem bound_integral {g : Space → ℝ} {D A : ℝ}
    (h : ∀ᵐ p ∂volume, ‖g p‖ ≤ A) (k : ∀ p : Space, D < ‖p‖ → g p = 0) :
    ‖∫ p, g p‖ ≤ volume.real (closedBall (0:Space) D) * A := by
  have m : Integrable ((closedBall (0:Space) D).indicator (fun _ => A)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (C:=A) measure_closedBall_lt_top.ne)
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_closedBall]
  apply norm_integral_le_of_norm_le m
  filter_upwards [h] with p hp
  by_cases l : p ∈ closedBall (0:Space) D
  · rw [indicator_of_mem l]
    exact hp
  rw [indicator_of_notMem l,k _ (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr l)),norm_zero]

theorem sample_bound {v : Cell} (b : Box M v) {D A : ℝ}
    (i : Fin 6) (k : ∀ p, |h p| ≤ A) (out : ∀ p, D < ‖p‖ → h p = 0) :
    ‖sample i h v‖ ≤ volume.real (closedBall (0:Space) D) * (M*A) := by
  apply bound_integral
  · filter_upwards [species_ae b i] with p hp
    rw [norm_mul,Real.norm_of_nonneg hp.1,Real.norm_eq_abs]
    exact mul_le_mul hp.2 (k _) (abs_nonneg _) (hp.1.trans hp.2)
  intro p hp
  rw [out p hp,mul_zero]

theorem sample_finite (h : Space → ℝ) (k : HasCompactSupport h) (c : Continuous h)
    (v : Cell) (i : Fin 6) :
    Integrable (fun p => v (i,p) * h p) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c
  have a := Measure.ae_count_iff.mp (L1.integrable_coeFn v).prod_right_ae i
  exact a.mul_bdd c.aestronglyMeasurable (ae_of_all _ b)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
