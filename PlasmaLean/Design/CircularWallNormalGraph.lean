/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGlueNormal
public import PlasmaLean.Design.CircularWallReadableNear
public import PlasmaLean.Design.CircularWallReadablePeriod
public import PlasmaLean.Design.CircularWallUniformFace
public import PlasmaLean.Design.CircularWallHeightLift
public import PlasmaLean.Design.CircularWallHeightPositive

/-! # Exterior periodic surfaces close in the first derivative are positive normal graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem CurvedFace.normal_graph (i : CurvedFace) {D : Set Space} (o : i.Outward D)
    {d : ℝ} (pd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : Plane → Space, ContDiff ℝ 1 Y →
      Function.Periodic Y ((2*π,0) : Plane) → Function.Periodic Y ((0,2*π) : Plane) →
      Disjoint (range Y) (closure D) → C1Move i.toTestFace.map Y ε →
      ∃ b : Label, Height b d ∧ range Y = range (fun q => i.tube (b q,q)) := by
  obtain ⟨a,pa,inj⟩ := i.tube_unique_small
  obtain ⟨h,ph,pos⟩ := i.height_positive o pd
  obtain ⟨δ,pδ,get⟩ := uniform_face _ (i.readable_per a h) (i.readable_near pa ph)
  refine ⟨δ/2,half_pos pδ,?_⟩
  intro Y cy px py dis mv
  obtain ⟨f,cf,eq,close,low,der⟩ := i.glue_normal cy inj (fun q => get q _
    (lt_of_le_of_lt (max_le (mv q).1 (mv q).2) (half_lt_self pδ)))
  rw [← eq] at dis ⊢
  refine i.height_lift cf ?_ (fun q => pos _ (low q)
    (Set.disjoint_left.mp dis (mem_range_self (f := i.tube ∘ f) q))) der
  intro p hp q
  have yp : Function.Periodic Y p := by rcases hp with rfl|rfl <;> assumption
  apply inj (q+p) (mem_ball.mpr (close _))
  · rw [mem_ball]
    have e : ((0:ℝ),q+p) = ((0:ℝ),q) + (0,p) := by simp
    rw [e,dist_add_right]
    exact close q
  · rw [i.tube_per p hp (f q),← Function.comp_apply (f := i.tube) (g := f),
      ← Function.comp_apply (f := i.tube) (g := f) (x := q),eq,yp q]

end Persist

end PlasmaLean.Circular.Construction.Flow
