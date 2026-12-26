/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAngularBound

/-! # Dual angular tests from compactly supported lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



open Newton




def dirichlet (u : Space → ℝ) := ∫ x, ‖gradient u x‖^2

theorem dirichlet_bound {u : Space → ℝ} (cu : ContDiff ℝ 1 u) (ku : HasCompactSupport u)
    (D : Set Space) : (∫ x in D, ‖gradient u x‖^2) ≤ dirichlet u := by
  have cg : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cu.continuous_fderiv one_ne_zero)
  have kg : HasCompactSupport (gradient u) :=
    (ku.fderiv ℝ).comp_left (show (InnerProductSpace.toDual ℝ Space).symm 0 = 0 by simp)
  have m : MemLp (gradient u) 2 volume := cg.memLp_of_hasCompactSupport kg
  exact setIntegral_le_integral (by simpa only [sq] using! m.norm.integrable_mul m.norm) (Eventually.of_forall fun _ => sq_nonneg _)

def AngularLift (i j : CurvedFace) (d : AnglePoint) (w : Label) (C : ℝ) : Prop :=
  Continuous w ∧ ∃ (r s : Label) (u v : Space → ℝ),
    ContDiff ℝ 1 r ∧ ContDiff ℝ 1 s ∧
    (∀ q, i.area q • (r q • i.U q + s q • i.V q) = d) ∧
    ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
    u ∘ i.toTestFace.map = w*r ∧ v ∘ i.toTestFace.map = w*s ∧
    (∀ q, u (j.toTestFace.map q) = 0) ∧ (∀ q, v (j.toTestFace.map q) = 0) ∧
    dirichlet u + dirichlet v + remainderCost i r s w ≤ C

variable {i o : CurvedFace} {h k w : Label} {d : AnglePoint} {C : ℝ}


variable (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : ShapeDerivative i o h k)

include oi oo axis ci co nest a

theorem AngularLift.inner (ch : ContDiff ℝ 1 h) (test : AngularLift i o d w C) :
    angularTest h w d ^ 2 ≤ 3 * C * totalEnergy a a := by
  obtain ⟨cw,r,s,u,v,cr,cs,fr,cu,ku,cv,kv,eu,ev,zu,zv,b⟩ := test
  apply (inner_angular_energy oi oo axis ci co nest a ch cr cs cw d fr cu cv eu ev zv).trans
  apply mul_le_mul_of_nonneg_right _ ((weightedRow_nonneg i h).trans a.parts_le.2.2.2.1)
  exact mul_le_mul_of_nonneg_left ((add_le_add_left
    (add_le_add (dirichlet_bound cu ku _) (dirichlet_bound cv kv _)) _).trans b) (by norm_num)

theorem AngularLift.outer (ch : ContDiff ℝ 1 k) (test : AngularLift o i d w C) :
    angularTest k w d ^ 2 ≤ 3 * C * totalEnergy a a := by
  obtain ⟨cw,r,s,u,v,cr,cs,fr,cu,ku,cv,kv,eu,ev,zu,zv,b⟩ := test
  apply (outer_angular_energy oi oo axis ci co nest a ch cr cs cw d fr cu cv kv eu ev zu).trans
  apply mul_le_mul_of_nonneg_right _ ((weightedRow_nonneg i h).trans a.parts_le.2.2.2.1)
  exact mul_le_mul_of_nonneg_left ((add_le_add_left
    (add_le_add (dirichlet_bound cu ku _) (dirichlet_bound cv kv _)) _).trans b) (by norm_num)


end PlasmaLean.Circular.CoilControl.SmoothBoundary
