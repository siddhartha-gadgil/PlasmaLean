/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellFine
public import PlasmaLean.Design.CircularShellTangent
public import PlasmaLean.Design.CircularShellTransfer

/-! # Simultaneous control of tangency and pressure errors -/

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

open Stress PhaseData

def Defect (U : Set Space) (B W : Space → Space) (L t ε : ℝ) (K : Map3) :=
  range K ⊆ U ∧ ∀ q,
    |‖L • W (K q)‖^2 - (‖L • B (K q)‖^2 + t)| < ε ∧
    ∃ v, ‖L • W (K q) - fderiv ℝ K q v‖ < ε

theorem defect_move {R z : ℝ → ℝ → ℝ} {B W : Space → Space} {V U : Set Space} {L t ε : ℝ}
    (i : EmbeddedTorus R z) (vb : VacuumField V B) (vw : VacuumField U W)
    (sub : range (torusMap R z) ⊆ V) (su : range (torusMap R z) ⊆ U)
    (tan : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = W (torusMap R z q))
    (jump : ∀ x ∈ range (torusMap R z), ‖L • W x‖^2 = ‖L • B x‖^2 + t)
    (pe : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {Y : Map3}, C1Move (torusMap R z) Y δ →
      Defect U B W L t ε Y := by
  let f := fun x => |‖L • W x‖^2 - (‖L • B x‖^2 + t)|
  have inc : range (torusMap R z) ⊆ interior (U ∩ {x | f x < ε}) := by
    intro x hx
    have cw := vw.contDiffOn.continuousOn.continuousAt (vw.isOpen.mem_nhds (su hx))
    have cb := vb.contDiffOn.continuousOn.continuousAt (vb.isOpen.mem_nhds (sub hx))
    have cf : ContinuousAt f x := by unfold f; fun_prop
    have lt : f x < ε := by simp [f,jump x hx,pe]
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem (vw.isOpen.mem_nhds (su hx)) (cf (gt_mem_nhds lt)))
  obtain ⟨a,pa,near⟩ := i.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open
    isOpen_interior inc
  have ts (q) : ∃ v, fderiv ℝ (torusMap R z) q v = (L • W) (torusMap R z q) := by
    obtain ⟨v,hv⟩ := tan q
    exact ⟨L • v,by rw [map_smul,hv]; rfl⟩
  obtain ⟨b,pb,close⟩ := tangent_move i vw.isOpen su
    (continuousOn_const.smul vw.contDiffOn.continuousOn) ts pe
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro Y m
  have ok (q) : Y q ∈ U ∩ {x | f x < ε} := by
    apply interior_subset (near ?_)
    apply closedBall_subset_cthickening (mem_range_self q)
    rw [mem_closedBall,dist_eq_norm]
    exact (m q).1.trans (min_le_left _ _)
  exact ⟨by rintro _ ⟨q,rfl⟩; exact (ok q).1,fun q => ⟨(ok q).2,
    close (Y := Y) (fun u => ⟨(m u).1.trans (min_le_right _ _),
      (m u).2.trans (min_le_right _ _)⟩) q⟩⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
