/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentAdmits

/-! # Translating a local slab along a unit interval -/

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


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open PlanarResponse PlanarResponse.Opening
namespace Transit

variable {κ : ℝ≥0} {ρ h : ℝ} {x n : Space} {q : Plane}


variable {u : Space} {R K z a : ℝ} {F : Space → ℝ}

def patch (R z h : ℝ) := closedBall (0:Space) R ∩ {x | |x 1 - z| ≤ h}

theorem patch_meas (R z h : ℝ) : MeasurableSet (patch R z h) :=
  measurableSet_closedBall.inter (measurableSet_le (by fun_prop) measurable_const)

theorem support_shift (hu : u 1 = 1) (b : ‖u‖ ≤ K) (ha : a ∈ Icc (0:ℝ) 1)
    (m : x + a • u ∈ patch R z h) :
    x ∈ closedBall (0:Space) (R+K) ∧ a ∈ Icc (z - x 1 - h) (z - x 1 + h) := by
  obtain ⟨l,r⟩ := m
  have v := mem_closedBall_zero_iff.mp l
  have q : ‖a • u‖ ≤ K := by
    rw [norm_smul,Real.norm_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans b
  constructor
  · rw [mem_closedBall_zero_iff]
    simpa only [add_sub_cancel_right] using
      (norm_sub_le (x + a • u) (a • u)).trans (add_le_add v q)
  change |(x + a • u) 1 - z| ≤ h at r
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hu,mul_one,abs_le] at r
  constructor <;> linarith

theorem exposure (hu : u 1 = 1) (b : ‖u‖ ≤ K) (p : 0 ≤ h)
    (nf : ∀ x, 0 ≤ F x)
    (invar : ∀ x (a : ℝ), F (x + a • u) = F x) (x : Space) :
    (∫ a in Icc (0:ℝ) 1, (patch R z h).indicator F (x+a • u)) ≤
      (2*h) * (closedBall (0:Space) (R+K)).indicator F x := by
  let B := closedBall (0:Space) (R+K)
  let D := Icc (z - x 1 - h) (z - x 1 + h)
  let g := D.indicator (fun _ => B.indicator F x)
  have i : Integrable g := by
    unfold g D
    exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have pos (x) : 0 ≤ B.indicator F x := indicator_nonneg (fun _ _ => nf _) _
  have j : ∀ᵐ a ∂volume.restrict (Icc (0:ℝ) 1),
      ‖(patch R z h).indicator F (x+a • u)‖ ≤ g a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    by_cases h : x+a • u ∈ patch R z h
    · obtain ⟨l,r⟩ := support_shift hu b ha h
      unfold g
      rw [indicator_of_mem h,indicator_of_mem (show a ∈ D from r),
        indicator_of_mem (show x ∈ B from l),invar,Real.norm_of_nonneg (nf _)]
    rw [indicator_of_notMem h,norm_zero]
    exact indicator_nonneg (fun _ _ => pos x) _
  have e : (∫ a, g a) = (2*h)*B.indicator F x := by
    unfold g D
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,max_eq_left (by linarith)]
    ring
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le i.restrict j).trans
  exact (setIntegral_le_integral i (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => pos x) _)).trans_eq e


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
