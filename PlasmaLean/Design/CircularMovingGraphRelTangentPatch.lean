/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentShift

/-! # The mass of a planar column in an arbitrarily narrow slab -/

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

theorem in_patch (hu : u 1 = 1) (b : ‖u‖ ≤ K) (p : 0 ≤ h)
    (nf : ∀ x, 0 ≤ F x) (m : Measurable F)
    (i : IntegrableOn F (closedBall 0 (R+K))) (invar : ∀ x (a : ℝ), F (x + a • u) = F x) :
    (∫ x in patch R z h, F x) ≤ (2*h) * ∫ x in closedBall 0 (R+K), F x := by
  let f := (patch R z h).indicator F
  have b₀ := (norm_nonneg _).trans b
  have j : Integrable f := (integrable_indicator_iff (patch_meas ..)).mpr
    (i.mono_set (inter_subset_left.trans
      (closedBall_subset_closedBall (le_add_of_nonneg_right b₀))))
  let g := fun (a : ℝ) (x : Space) => f (x + a • u)
  have c : Measurable (Function.uncurry g) :=
    (m.indicator (patch_meas ..)).comp (show Measurable (fun y : ℝ × Space =>
      y.2+y.1 • u) by fun_prop)
  have t : Integrable (Function.uncurry g)
      ((volume.restrict (Icc (0:ℝ) 1)).prod volume) := by
    rw [integrable_prod_iff c.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun a => j.comp_add_right (a • u),?_⟩
    have e (a : ℝ) : (∫ x, ‖f (x + a • u)‖) = ∫ x, ‖f x‖ :=
      integral_add_right_eq_self (fun x => ‖f x‖) _
    change Integrable (fun a : ℝ => ∫ x, ‖f (x + a • u)‖) _
    simp only [e]
    exact integrable_const _
  have eq : (∫ a in Icc (0:ℝ) 1, ∫ x, g a x) = ∫ x in patch R z h, F x := by
    simp only [g,integral_add_right_eq_self,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    norm_num [f,integral_indicator (patch_meas R z h)]
  rw [← eq,integral_integral_swap t]
  have ii := ((integrable_indicator_iff measurableSet_closedBall).mpr i).const_mul (2*h)
  have q := integral_mono t.integral_prod_right ii (exposure (R:=R) (z:=z) hu b p nf invar)
  rw [integral_const_mul,integral_indicator measurableSet_closedBall] at q
  exact q


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
