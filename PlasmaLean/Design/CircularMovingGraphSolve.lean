/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoad
public import PlasmaLean.Design.CircularMovingGraphMetric
public import PlasmaLean.Design.CircularMovingNeumannSeries

/-! # Weak Neumann correction under a compactly supported graph change -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Filter Topology Set Fields MeasureTheory CoilControl
open scoped ShapeCoefficient RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L U : Set Space} {B : Space → Space}

def WeakCorrection (U : Set Space) (B : Space → Space) (t : X) (u : gradientSpace U) :=
  ∀ v : gradientSpace U, (∫ y in U, ⟪metric D t y (u.val y),v.val y⟫) =
    ∫ y in U, ⟪B y - metric D t y (B y),v.val y⟫

private theorem load_pair (cp : IsCompact L) (fix : ∀ t y, y ∉ L → D t y = 0)
    (m : MemLp B 2 (volume.restrict (U ∩ L))) (A : X → ShapeCoefficient)
    (e : ∀ y, A 0 y = metric D 0 y) {t : X} (et : ∀ y, A t y = metric D t y)
    (v : gradientSpace U) : ⟪graphLoad cp m (A 0 - A t),v⟫ =
      ∫ y in U, ⟪B y - metric D t y (B y),v.val y⟫ := by
  have off (y) (hy : y ∉ L) : (A 0 - A t) y = 0 := by
    change A 0 y - A t y = 0
    rw [e,et]
    have near : (fun x => x + D t x) =ᶠ[𝓝 y] id := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hy] with x hx
      simp [fix t x hx]
    have j : jac D t y = jac D 0 y := by rw [jac_zero,jac,near.fderiv_eq,fderiv_id]
    simp [metric,j]
  rw [graphLoad_pair cp m _ off]
  apply integral_congr_ae
  filter_upwards with y
  change ⟪(A 0 y - A t y) (B y),v.val y⟫ = _
  rw [et,e,metric_zero,sub_apply,ContinuousLinearMap.id_apply]

theorem graph_solve (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (m : MemLp B 2 (volume.restrict (U ∩ L))) :
    ∃ (A : X → ShapeCoefficient) (u : X → gradientSpace U),
      ContDiffAt ℝ 1 A 0 ∧ (∀ᶠ t in 𝓝 0, ∀ y, A t y = metric D t y) ∧
      ContDiffAt ℝ 1 u 0 ∧ u 0 = 0 ∧
      HasFDerivAt u (-(graphLoad cp m).comp (fderiv ℝ A 0)) 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ w, WeakCorrection D U B t w ↔ w = u t := by
  obtain ⟨A,c,e⟩ := graph_metric D cp sm fix
  let I := ContinuousLinearMap.id ℝ (gradientSpace U)
  let T := fun t => I - compress U A t
  let b := fun t => graphLoad cp m (A 0 - A t)
  have ct : ContDiffAt ℝ 1 T 0 := contDiffAt_const.sub (compress_smooth U c)
  have cb : ContDiffAt ℝ 1 b 0 :=
    (graphLoad cp m).contDiff.contDiffAt.comp 0 (contDiffAt_const.sub c)
  have tz : T 0 = 0 := sub_eq_zero.mpr (compress_zero D U e.self_of_nhds).symm
  obtain ⟨cu,eq,z,d⟩ := Neumann.solve_tangent I ct cb tz (by simp [b])
  refine ⟨A,_,c,e,cu,z,?_,?_⟩
  · have db := (graphLoad cp m).hasFDerivAt.comp (0 : X)
      ((hasFDerivAt_const (A 0) (0 : X)).sub (c.differentiableAt one_ne_zero).hasFDerivAt)
    change HasFDerivAt b _ 0 at db
    simpa [db.fderiv,I] using d
  filter_upwards [eq,e] with t ht et
  intro w
  have pair := load_pair D cp fix m A e.self_of_nhds et
  rw [← ht]
  change _ ↔ w = b t + (w - compress U A t w)
  rw [show w = b t + (w - compress U A t w) ↔ compress U A t w = b t by
    rw [← sub_eq_iff_eq_add,sub_sub_cancel]]
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro v
    rw [compress_pair D U et,pair]
    exact h v
  · intro h v
    rw [← compress_pair D U et,← pair,h]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
