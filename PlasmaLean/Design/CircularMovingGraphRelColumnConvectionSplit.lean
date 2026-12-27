/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionError
public import PlasmaLean.Design.CircularMovingGraphRelColumnAngularMean

/-! # Isolating the angular rate on a momentum annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {a b : ℝ} {ν : Fin 6 → Space → ℝ}

theorem lap_void (pb : 0 < b) {p q : Space} (l : 2*b ≤ ‖p‖) (u : ‖q‖ ≤ b) :
    AngleTest.lap (atCenter b p) q = 0 := by
  have h (i) : AngleTest.curve (atCenter b p) i q = fun _ => 0 := by
    funext s
    apply bump_off pb
    have m : ‖AngleTest.orbit i q s‖ = ‖q‖ := (axisRotation i s).norm_map _
    have k := norm_sub_norm_le p (AngleTest.orbit i q s)
    linarith
  simp [AngleTest.lap,h]

def weightedPhase (N : Space → ℝ) (F : Y → ℝ) (x : Y) := N x.2 * F x

theorem weighted_local {N : Space → ℝ} {F : Y → ℝ} (h : Line.Bounded N)
    (j : LocallyIntegrable F volume) : LocallyIntegrable (weightedPhase N F) volume := by
  obtain ⟨D,b⟩ := h.2
  intro x
  obtain ⟨s,v,i⟩ := j x
  exact ⟨s,v,Integrable.bdd_mul i (h.1.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun _ => b _)⟩

theorem action_split {N : Space → ℝ} {x : Y} (pb : 0 < b) (l : 2*b ≤ ‖x.2‖)
    (e : ℝ) (E B : ℝ → Space) (i : Fin 6) (eq : ∀ q, b ≤ ‖q‖ → N q = ν i q)
    (a : ℝ) (y : Y) :
    Average.V (masses i) y.2 2 * atCenter b x.2 y.2 * deriv (atCenter a x.1) y.1 +
      momentumAction e (E y.1) (B y.1) ν i (atCenter b x.2) y.2 * atCenter a x.1 y.1 =
      -fderiv ℝ (rectangle a b) (x-y) (velocityField e E B i y) +
      N y.2 * angular (fun z => rectangle a b (z-y)) x := by
  have d : ν i y.2 * AngleTest.lap (atCenter b x.2) y.2 =
      N y.2 * AngleTest.lap (atCenter b x.2) y.2 := by
    rcases le_total b ‖y.2‖ with u|u
    · rw [eq _ u]
    simp only [lap_void pb l u,mul_zero]
  rw [momentumAction,d,angular_rectangle,center_action,center_deriv,rectangle_deriv]
  simp only [velocityField,Prod.fst_sub,Prod.snd_sub,atCenter]
  ring

theorem cube_restriction (α : ℝ) (hb : 0 < b) :
    Line.Bounded (fun p : Space => α / max b ‖p‖ ^ 3) := by
  refine ⟨by fun_prop,‖α‖/b^3,fun p => ?_⟩
  rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ max b ‖p‖ ^ 3)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ hb.le (le_max_left _ _) 3)

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
