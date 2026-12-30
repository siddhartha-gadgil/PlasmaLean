/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularJump

/-! # Uniform L² control of angular scattering on the comparison correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}

variable {α : Fin 6 → ℝ} {γ : ℝ} {ν₀ : Fin 6 → ℝ → ℝ}


theorem Annular.jump_peak (a : Annular F) (p : ∀ i, 0 ≤ α i) (A R : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ γ > (0:ℝ), ∀ z ∈ cylinder A R,
      |jump (fun i r => α i/r^3) γ F z| ≤ B := by
  obtain ⟨C,n,k⟩ := a.toSmooth.jump_estimate p A R
  obtain ⟨d,h,t⟩ := a.inner
  have pos : 0 ≤ C*‖α‖/d^2 := by positivity
  refine ⟨_,pos,?_⟩
  intro γ g z e
  by_cases m : ‖z.2.2‖ ≤ d
  · rw [jump_zero (w:=fun _ j => t _ (j.le.trans m)),abs_zero]
    exact pos
  have b := h.trans (not_le.mp m)
  refine (k γ g z e).trans ?_
  calc
    _ = C * α z.2.1 / ‖z.2.2‖^2 := by field_simp
    _ ≤ C * ‖α‖ / ‖z.2.2‖^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (norm_le_pi_norm α z.2.1)) n) (sq_nonneg _)
    _ ≤ C * ‖α‖ / d^2 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ h.le (le_of_not_ge m) 2)

theorem Annular.jump_bound (a : Annular F) (p : ∀ i, 0 ≤ α i) :
    ∃ B ≥ (0:ℝ), ∀ γ > (0:ℝ), Bound (jump (fun i r => α i/r^3) γ F) B := by
  obtain ⟨A,R,h⟩ := a.toSmooth.test.cylinder
  obtain ⟨C,_,k⟩ := a.jump_peak p A R
  have b := cylinder_compact A R
  let V := (cylinder A R).indicator (fun _ => C)
  have m : MemLp V 2 ν :=
    memLp_indicator_const _ b.measurableSet.nullMeasurableSet _ (Or.inr b.measure_lt_top.ne)
  refine ⟨size V,size_nonneg _,?_⟩
  intro γ g
  have u := (jump_meas (cubic_measurable α) γ a.toSmooth.test.continuous.measurable).aestronglyMeasurable
    (μ:=ν)
  have j (z : Phase) : ‖jump (fun i r => α i/r^3) γ F z‖ ≤ ‖V z‖ := by
    by_cases v : z ∈ cylinder A R
    · rw [show V z = C from indicator_of_mem v _]
      exact (k γ g z v).trans (le_abs_self _)
    rw [jump_outside _ _ (fun z h' => (h z h').1) v,norm_zero]
    exact norm_nonneg _
  exact ⟨m.mono u (Eventually.of_forall j),ENNReal.toReal_mono m.eLpNorm_lt_top.ne
    (eLpNorm_mono u j)⟩

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
