/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentSmooth

/-! # The energy completion using only smooth test gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit

open scoped ContDiff

/-- Compact smooth ambient functions, restricted by their gradients. -/
abbrev SmoothPotential := {f : potentials // ContDiff ℝ ∞ f.val}

def smoothMap (D : Set Space) (u : SmoothPotential) := testMap D u.val

theorem smooth_dense (D : Set Space) : DenseRange (smoothMap D) := by
  intro M
  apply closure_minimal _ isClosed_closure ((testMap_dense D) M)
  rintro _ ⟨f,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε pε
  obtain ⟨K,cK,s⟩ := smooth_gradient f
  let V := (volume.restrict D).real K
  have hv : 0 ≤ V := measureReal_nonneg
  let b := ε / (V+1)
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨g,cg,d⟩ := s b pb
  refine ⟨_,mem_range_self (f := smoothMap D) (⟨g,cg⟩ : SmoothPotential),?_⟩
  rw [dist_comm,dist_eq_norm,smoothMap,← map_sub]
  have m : (volume.restrict D) K ≠ ⊤ :=
    ne_top_of_le_ne_top cK.measure_lt_top.ne (Measure.restrict_le_self _)
  have cost : ‖testMap D (g-f)‖^2 ≤ b^2 * V := by
    rw [testMap_sq]
    calc
      _ ≤ ∫ x in D, K.indicator (fun _ => b^2) x := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
          ((integrableOn_const m).integrable_indicator cK.measurableSet)
        filter_upwards with x
        specialize d x
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx] at *
          exact pow_le_pow_left₀ (norm_nonneg _) d _
        · rw [indicator_of_notMem hx] at *
          simpa using pow_le_pow_left₀ (norm_nonneg _) d 2
      _ = _ := by
        rw [integral_indicator cK.measurableSet,setIntegral_const,smul_eq_mul,mul_comm]
  have bv : b * (V+1) = ε := div_mul_cancel₀ _ (by positivity)
  have y : b^2 * V < ε^2 := by
    rw [← bv,mul_pow]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  nlinarith

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
