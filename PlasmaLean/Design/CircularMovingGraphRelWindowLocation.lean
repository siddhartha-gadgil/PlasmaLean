/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowScreen

/-! # A single detector location chosen by geometry before any launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Sample


variable {h M Λ : ℝ}

theorem screen_average {S : Set Space} (c : IsCompact S) (ph : 0 < h) (pl : 0 < Λ) :
    ∃ s ∈ band (h/2) Λ, (∫ z in S, screen s (Spatial.back z)) ≤
      (20*π) * volume.real S / (h * Λ) := by
  let A := band (h/2) Λ
  let F := fun p : ℝ × Space => screen p.1 (Spatial.back p.2)
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr c.measure_lt_top.ne
  let ν := (volume.restrict A).prod (volume.restrict S)
  have i : Integrable F ν := by
    have d : Continuous F := by unfold F screen Spatial.back; fun_prop (disch := intros; positivity)
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' d.aestronglyMeasurable
    filter_upwards with x
    have a : F x ∈ Icc (0:ℝ) 1 := (screen_slow _).range _
    rw [Real.norm_of_nonneg a.1]
    exact a.2
  have b : (∫ p, F p ∂ν) ≤ 20*π * volume.real S := by
    rw [integral_prod_symm _ i]
    refine (integral_mono i.integral_prod_right (integrable_const (20*π)) ?_).trans_eq ?_
    · intro z
      have a := screen_mass (Spatial.back z)
      have j : Integrable (fun s => screen s (Spatial.back z)) := by
        by_contra e
        rw [integral_undef e] at a
        linarith [Real.pi_pos]
      exact (setIntegral_le_integral j (.of_forall fun s => ((screen_slow s).range _).1)).trans_eq a
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  have pos : 0 < volume.real A := by
    rw [band_length pl (half_pos ph)]
    positivity
  have ne : volume.restrict A ≠ 0 := by
    rw [← measureReal_restrict_apply_univ A] at pos
    intro z
    rw [z] at pos
    simp at pos
  obtain ⟨s,g,k⟩ := exists_notMem_null_le_average ne i.integral_prod_left
    (ae_iff.mp (ae_restrict_mem (show MeasurableSet A from measurableSet_Ioo)))
  refine ⟨s,not_not.mp g,k.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,band_length pl (half_pos ph),← integral_prod _ i]
  exact (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr (by positivity))).trans_eq
    (by field_simp)

def Located (v : TraceVacuum l j A₀ B₀ D₀ E₀) (h M Λ s : ℝ) : Prop :=
  s ∈ band (h/2) Λ ∧
    (∫ z in MeteredRun.collar v (SI.light*Λ) (SI.light*13), screen s (Spatial.back z)) ≤
      20*π * SI.light * M / h * (SI.light*Λ)

theorem locate (ph : 0 < h) (pl : 0 < Λ) (cb : CollarBound v M Λ) :
    ∃ s, Located v h M Λ s := by
  obtain ⟨s,a,b⟩ := screen_average (collar_compact v (mul_pos light_pos pl)
    (SI.light*13)) ph pl
  refine ⟨s,a,b.trans ?_⟩
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cb
    (by positivity : (0:ℝ) ≤ 20*π)) (mul_pos ph pl).le).trans_eq (by field_simp)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
