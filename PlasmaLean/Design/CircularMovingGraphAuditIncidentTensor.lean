/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditFarTraces
public import PlasmaLean.Design.CircularMovingSheetExterior

/-! # The volume remainder in the magnetic Green formula -/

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
/-- A global extension can be arbitrary away from a neighbourhood of the
sheet. Its divergence and skew derivative appear only as volume sources. -/
def error (B : Space → Space) (v x k : Space) :=
  ⟪k,v⟫ * fieldDiv B x - ⟪k,fderiv ℝ B x v⟫ + ⟪fderiv ℝ B x k,v⟫

theorem vanishes {B : Space → Space} {x : Space} (d : fieldDiv B x = 0)
    (c : fieldCurl B x = 0) (v k : Space) : error B v x k = 0 := by
  unfold error
  rw [d,inner_apply_symm_of_curlOp_eq_zero c k v,real_inner_comm (fderiv ℝ B x v) k]
  ring

theorem full_div {B K : Space → Space} {x : Space} (db : DifferentiableAt ℝ B x)
    (dk : DifferentiableAt ℝ K x) (hk : fieldCurl K x = 0)
    (v : Space) :
    fieldDiv (tensor B K v) x = ⟪B x,v⟫ * fieldDiv K x + error B v x (K x) := by
  have dc : DifferentiableAt ℝ (fun _ : Space => v) x := differentiableAt_const _
  have diff {f g : Space → Space} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
      fieldDiv (fun t => f t - g t) x = fieldDiv f x - fieldDiv g x := by
    change fieldDiv (f - g) x = _
    rw [fieldDiv,fderiv_sub a b,divOp_sub]
    rfl
  have z : fieldDiv (fun _ => v) x = 0 := by simp [fieldDiv,divOp]
  unfold tensor error
  erw [diff ((dk.inner ℝ dc).smul db) (((dk.inner ℝ db).smul dc).sub ((db.inner ℝ dc).smul dk)),
    diff ((dk.inner ℝ db).smul dc) ((db.inner ℝ dc).smul dk),
    fieldDiv_smul (dk.inner ℝ dc) db,fieldDiv_smul (dk.inner ℝ db) dc,
    fieldDiv_smul (db.inner ℝ dc) dk,z]
  simp only [QSRank.along,fderiv_inner_apply ℝ dk dc,fderiv_inner_apply ℝ dk db,
    fderiv_inner_apply ℝ db dc,fderiv_const_apply,zero_apply,inner_zero_right]
  rw [inner_apply_symm_of_curlOp_eq_zero hk (B x) v]
  ring

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
