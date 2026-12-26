/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolve
public import PlasmaLean.Design.CircularMovingGraphMetricVariation

/-! # First variation of the weak Neumann correction under a compactly supported graph change -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Filter Topology Set Fields MeasureTheory CoilControl
open scoped ShapeCoefficient RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L U : Set Space} {B : Space → Space}

theorem graph_response (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (m : MemLp B 2 (volume.restrict (U ∩ L))) :
    ∃ u : X → gradientSpace U, ContDiffAt ℝ 1 u 0 ∧ u 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ w, WeakCorrection D U B t w ↔ w = u t) ∧
      ∀ t (v : gradientSpace U), ⟪fderiv ℝ u 0 t,v⟫ =
        -(∫ y in U, ⟪firstVariation (D t) y (B y),v.val y⟫) := by
  obtain ⟨A,u,c,e,u',z,d,h⟩ := graph_solve D cp sm fix m
  refine ⟨u,u',z,h,?_⟩
  intro t v
  have off (y) (hy : y ∉ L) : (fderiv ℝ A 0 t) y = 0 := by
    have near : D t =ᶠ[𝓝 y] (fun _ => (0 : Space)) := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hy] with x hx
      exact fix t x hx
    rw [metric_fderiv D sm c e]
    simp [firstVariation,Vacuum.fieldDiv,near.fderiv_eq,Vacuum.divOp]
    ext v
    simp
  rw [d.fderiv]
  change ⟪-graphLoad cp m (fderiv ℝ A 0 t),v⟫ = _
  rw [inner_neg_left,graphLoad_pair cp m _ off]
  simp only [metric_fderiv D sm c e]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
