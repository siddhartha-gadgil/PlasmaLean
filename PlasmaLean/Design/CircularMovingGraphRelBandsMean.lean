/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsBoth

/-! # A common eventual bound under the poloidal integral -/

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
open Conduction.Transit
namespace Bands

variable {κ : ℝ≥0} {ρ R K d : ℝ} {x n : Space} {q : Plane}
    {Ψ : Space ≃ₜ Space} {j : CurvedFace}


theorem eventual_mean {f : ℕ → ℝ → ℝ} {A B : ℝ}
    (m : ∀ n, Measurable (f n)) (b : ∀ n x, f n x ∈ Icc 0 A)
    (p : 0 ≤ B) (e : ∀ x, ∀ᶠ n in atTop, f n x ≤ B) :
    ∀ᶠ n in atTop, (∫ x in window, f n x) ≤ 2*π*B + 1 := by
  have : IsFiniteMeasure (volume.restrict window) := by unfold window; infer_instance
  let g n x := max (f n x - B) 0
  have m' (n) : Measurable (g n) := ((m n).sub measurable_const).max measurable_const
  have k (n x) : ‖g n x‖ ≤ A := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ p |>.trans (b n x).2) ((b n x).1.trans (b n x).2)
  have t : Tendsto (fun n => ∫ x in window, g n x) atTop (𝓝 0) := by
    rw [← show (∫ _ in window, (0:ℝ)) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => A)
      (fun n => (m' n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (k n)) (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e x] with n h
    exact (max_eq_right (sub_nonpos.mpr h)).symm
  filter_upwards [t.eventually_le_const zero_lt_one] with n h
  have i : IntegrableOn (g n) window :=
    (integrable_const A).mono' (m' n).aestronglyMeasurable (ae_of_all _ (k n))
  have q : (∫ x in window, f n x) ≤ ∫ x in window, B + g n x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => (b n x).1)
      ((integrable_const _).add i) (ae_of_all _ fun x => ?_)
    change f n x ≤ B + g n x
    linarith only [show f n x - B ≤ g n x from le_max_left _ _]
  rw [integral_add (integrable_const _) i,setIntegral_const,window_size,smul_eq_mul] at q
  exact q.trans (add_le_add le_rfl h)


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
