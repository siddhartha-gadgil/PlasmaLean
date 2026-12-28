/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossResize

/-! # Two distinct powers of the radius for a translated torus -/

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


namespace Gross

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

theorem amount_resize (X : Angle → Space) (i : Fin 4) (w : Space → ℝ)
    (u : Space) (d : ℝ) (J : Set ℝ) :
    amount x (resize u d ∘ X) i w J = d^2 * amount x X i w J := by
  rw [← amount_scale,amount,amount]
  have q (z : Angle) : fderiv ℝ (resize u d ∘ X) z = fderiv ℝ (d • X) z := by
    change fderiv ℝ (fun y => (d • X) y + u) z = _
    rw [fderiv_add_const]
  apply integral_congr_ae
  filter_upwards with z
  simp only [integrand,normal,q]

theorem large_fraction {R z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R z)
    (A : Set Space) (M : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : PulseSpecies,
      M * (d^3 * initial A i) <
        d^2 * amount x (torusMap R z) (position i) (fun _ => 1) I := by
  have h (i : PulseSpecies) : ∀ᶠ d : ℝ in 𝓝[>] 0, d * (M * initial A i) <
      amount x (torusMap R z) (position i) (fun _ => 1) I := by
    have q : Continuous (fun d : ℝ => d * (M * initial A i)) := by fun_prop
    have p : 0 * (M * initial A i) <
        amount x (torusMap R z) (position i) (fun _ => 1) I := by
      simpa using positive_amount x e i
    exact (q.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds p)
  have p : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  filter_upwards [p,h .deuterium,h .tritium,h .electron] with d pd k l m i
  rw [show M * (d^3 * initial A i) = d^2*(d*(M*initial A i)) from by ring]
  exact mul_lt_mul_of_pos_left (by cases i <;> assumption) (sq_pos_of_pos pd)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
