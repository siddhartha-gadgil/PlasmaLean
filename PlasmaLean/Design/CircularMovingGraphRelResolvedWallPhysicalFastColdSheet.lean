/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdScale

/-! # A uniform reverse bound on the mollified mass of a smooth sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

open Forms
variable {O : Set Space} {b : Surface O} {d : Space → ℝ} {t : ℝ}

theorem no_sheet (l : Level b d) (p : 0 < r) {z : Space}
    (empty : ∀ y ∈ frontier O, y ∉ ball z r) : mass r (areaMeasure b) z = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [l.support] with y hy
  exact Mollifier.zero p (by rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt (empty y hy))

theorem sheet_unit (l : Level b d) {y : Space} (h : y ∈ frontier O) :
    ‖gradient d y‖ = 1 := by
  rw [l.front] at h
  obtain ⟨q,rfl⟩ := h
  rw [l.normal,b.unit]

/-- Nearby normals make a uniformly acute angle. Only compactness of the
boundary and continuity of the normal enter the choice of small radius. -/
theorem acute (l : Level b d) (h : t < 1) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ z : Space, ∀ p ∈ frontier O, p ∈ ball z r →
      ∀ y ∈ frontier O, y ∈ ball z r → t ≤ ⟪gradient d p,gradient d y⟫ := by
  have a : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
  obtain ⟨δ,p,q⟩ := Metric.uniformContinuousOn_iff.mp
    (a.uniformContinuousOn_of_continuous l.normal_continuous.continuousOn)
    (1-t) (by linarith)
  refine ⟨δ/2,half_pos p,?_⟩
  intro r e z w hw i y hy j
  have k : dist w y < δ := (dist_triangle w z y).trans_lt (by
    rw [dist_comm z y]
    linarith only [e.2,mem_ball.mp i,mem_ball.mp j])
  have f := q w hw y hy k
  rw [dist_eq_norm] at f
  have g := real_inner_le_norm (gradient d w) (gradient d w-gradient d y)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sheet_unit l hw] at g
  linarith only [f,g]

theorem reverse_sheet (l : Level b d) (h : t < 1) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ z : Space,
      t * mass r (areaMeasure b) z ≤ ‖gradient (fraction r O) z‖ := by
  obtain ⟨δ,p,q⟩ := acute l h
  refine ⟨δ,p,?_⟩
  intro r e z
  by_cases h : ∃ w ∈ frontier O, w ∈ ball z r
  · obtain ⟨w,hw,i⟩ := h
    have k := weighed (μ:=areaMeasure b) e.1 l.normal_continuous z
    have g := real_inner_le_norm (gradient d w) (gradient (fraction r O) z)
    rw [sheet_unit l hw,one_mul] at g
    refine le_trans ?_ g
    rw [gradient_fraction l e.1 z,sheetCurrent,← integral_inner k,mass,Mollifier.average,
      ← integral_const_mul]
    refine integral_mono_ae ((integrable_shift (Mollifier.smooth r).continuous
      (Mollifier.compact e.1) z).const_mul t) (k.const_inner _) ?_
    filter_upwards [l.support] with y hy
    change t * Mollifier.density r (z-y) ≤
      ⟪gradient d w,Mollifier.density r (z-y) • gradient d y⟫
    rw [real_inner_smul_right,mul_comm t]
    by_cases a : y ∈ ball z r
    · exact mul_le_mul_of_nonneg_left (q r e z w hw i y hy a) (Mollifier.nonneg e.1 _)
    rw [Mollifier.zero e.1 (show r ≤ ‖z-y‖ by
      rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt a),zero_mul,zero_mul]
  rw [no_sheet l e.1 (fun y g i => h ⟨y,g,i⟩),mul_zero]
  exact norm_nonneg _

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
