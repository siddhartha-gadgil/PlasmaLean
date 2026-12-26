/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEstimatedEquilibrium

/-! # Pressure variations at fixed geometry for the period and incident field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.TraceProduct
open Fields CoilControl
open scoped RealInnerProductSpace

variable {E W P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem control_variation (t : TraceProduct E W) (i : CurvedFace) (a b : P → E)
    (x : P) (c : ℝ) (base : t.Reference i a b x)
    {r : ℝ → P} (r0 : r 0 = x) {X Y : Space → Space}
    (da : ∀ z, HasDerivAt (fun s => t.field z (a (r s))) (X (i.toTestFace.map z)) 0)
    (db : ∀ z, HasDerivAt (fun s => t.field z (b (r s))) (Y (i.toTestFace.map z)) 0)
    (z : AnglePoint) :
    HasDerivAt (fun s => t.row z (t.residual c a b (r s)))
      (⟪Y (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫ -
       ⟪X (i.toTestFace.map z),i.X (i.toTestFace.map z)⟫) 0 := by
  have h := ((((db z).norm_sq.sub (da z).norm_sq).div_const 2).sub_const c)
  rw [r0,(base z).1,(base z).2,real_inner_comm (Y _),real_inner_comm (X _)] at h
  simp_rw [t.eval_residual]
  convert h using 1
  ring

variable {H J Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def periodPath (X : Type*) [Zero X] (h : J) (s : ℝ) : (X × ℝ) × J := ((0,s),h)
def incidentPath (X : Type*) [Zero X] (h w : J) (s : ℝ) : (X × ℝ) × J := (0,h+s • w)

variable (F : (H × ℝ) × J → Z) (h : J)

theorem period_direction (c : ContDiffAt ℝ 1 F (0,h)) (r : Z →L[ℝ] ℝ) :
    HasDerivAt (fun s => r (F (periodPath H h s))) (r (periodPart F h 1)) 0 := by
  have d : HasDerivAt (periodPath H h) ((0,1),0) 0 :=
    ((hasDerivAt_const (0:ℝ) (0:H)).prodMk (hasDerivAt_id' (0:ℝ))).prodMk
      (hasDerivAt_const (0:ℝ) h)
  have a : HasFDerivAt F (fderiv ℝ F (0,h)) (periodPath H h 0) :=
    (c.differentiableAt one_ne_zero).hasFDerivAt
  exact r.hasFDerivAt.comp_hasDerivAt 0 (a.comp_hasDerivAt 0 d)

theorem incident_direction (c : ContDiffAt ℝ 1 F (0,h)) (w : J) (r : Z →L[ℝ] ℝ) :
    HasDerivAt (fun s => r (F (incidentPath H h w s))) (r (incidentPart F h w)) 0 := by
  have d : HasDerivAt (incidentPath H h w) (0,w) 0 := by
    simpa only [one_smul] using!
      (hasDerivAt_const (0:ℝ) (0:H × ℝ)).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add h)
  have a : HasFDerivAt F (fderiv ℝ F (0,h)) (incidentPath H h w 0) := by
    rw [show incidentPath H h w 0 = (0,h) by simp [incidentPath]]
    exact (c.differentiableAt one_ne_zero).hasFDerivAt
  exact r.hasFDerivAt.comp_hasDerivAt 0 (a.comp_hasDerivAt 0 d)

variable (t : TraceProduct E W) (i : CurvedFace) (a b : (H × ℝ) × J → E)
  (c : ℝ) (R : Z →L[ℝ] W)

theorem period_row (cf : ContDiffAt ℝ 1 F (0,h))
    (eval : ∀ x, R (F x) = t.residual c a b x) (base : t.Reference i a b (0,h))
    {X Y : Space → Space}
    (da : ∀ z, HasDerivAt (fun s => t.field z (a (periodPath H h s))) (X (i.toTestFace.map z)) 0)
    (db : ∀ z, HasDerivAt (fun s => t.field z (b (periodPath H h s))) (Y (i.toTestFace.map z)) 0)
    (z : AnglePoint) :
    t.row z (R (periodPart F h 1)) =
      ⟪Y (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫ -
      ⟪X (i.toTestFace.map z),i.X (i.toTestFace.map z)⟫ := by
  have d := period_direction F h cf ((t.row z).comp R)
  simp only [ContinuousLinearMap.comp_apply,eval] at d
  exact d.unique (t.control_variation i a b _ c base (r := periodPath H h) rfl da db z)

theorem incident_row (cf : ContDiffAt ℝ 1 F (0,h))
    (eval : ∀ x, R (F x) = t.residual c a b x) (base : t.Reference i a b (0,h))
    (w : J) {X Y : Space → Space}
    (da : ∀ z, HasDerivAt (fun s => t.field z (a (incidentPath H h w s))) (X (i.toTestFace.map z)) 0)
    (db : ∀ z, HasDerivAt (fun s => t.field z (b (incidentPath H h w s))) (Y (i.toTestFace.map z)) 0)
    (z : AnglePoint) :
    t.row z (R (incidentPart F h w)) =
      ⟪Y (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫ -
      ⟪X (i.toTestFace.map z),i.X (i.toTestFace.map z)⟫ := by
  have d := incident_direction F h cf w ((t.row z).comp R)
  simp only [ContinuousLinearMap.comp_apply,eval] at d
  exact d.unique (t.control_variation i a b _ c base (r := incidentPath H h w)
    (by simp [incidentPath]) da db z)

end PlasmaLean.Circular.Construction.Flow.Persist.TraceProduct
