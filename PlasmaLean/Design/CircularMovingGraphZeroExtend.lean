/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakShape

/-! # Zero extension of a Laplacian with vanishing boundary jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
variable {U : Set Space} {b : Space → ℝ} {i o : CurvedFace}

theorem indicator_one (c : ContDiff ℝ 1 b)
    (z : ∀ x ∈ frontier U, b x = 0 ∧ fderiv ℝ b x = 0) :
    ContDiff ℝ 1 (U.indicator b) := by
  obtain ⟨d,e⟩ := contDiff_one_iff_fderiv.mp c
  have a (x : Space) : HasFDerivAt (U.indicator b) (U.indicator (fderiv ℝ b) x) x := by
    by_cases h : x ∈ interior U
    · rw [indicator_of_mem (interior_subset h)]
      apply (d x).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy using indicator_of_mem hy _
    by_cases k : x ∈ closure U
    · obtain ⟨p,q⟩ := z x ⟨k,h⟩
      have r : U.indicator b x = 0 := by simp [indicator,p]
      have s : U.indicator (fderiv ℝ b) x = 0 := by simp [indicator,q]
      have t := hasFDerivAt_iff_isLittleO.mp (d x).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO]
      simp only [p,q,r,s,zero_apply,sub_zero] at t ⊢
      apply Asymptotics.IsLittleO.of_bound
      intro ε hε
      filter_upwards [t.bound hε] with y hy
      exact le_trans (norm_indicator_le_norm_self _ _) hy
    · rw [indicator_of_notMem (mt (fun h => subset_closure h) k)]
      apply (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds k] with y hy
      exact indicator_of_notMem (mt (fun h => subset_closure h) hy) _
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (a x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (U.indicator b) = U.indicator (fderiv ℝ b) from funext fun x => (a x).fderiv]
  exact e.indicator fun x hx => (z x hx).2

theorem zero_extend (c : ContDiff ℝ 3 b) (k : HasCompactSupport b)
    (z : ∀ x ∈ frontier U, fieldDiv (gradient b) x = 0 ∧
      fderiv ℝ (fieldDiv (gradient b)) x = 0) :
    ContDiff ℝ 1 (U.indicator (fieldDiv (gradient b))) ∧
      HasCompactSupport (U.indicator (fieldDiv (gradient b))) := by
  have cg : ContDiff ℝ 2 (gradient b) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (c.fderiv_right (by norm_num))
  have cd : ContDiff ℝ 1 (fderiv ℝ (gradient b)) := cg.fderiv_right (by norm_num)
  refine ⟨indicator_one ?_ z, ?_⟩
  · unfold fieldDiv divOp
    fun_prop
  · have kg : HasCompactSupport (gradient b) := by
      refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
      intro x hx he
      exact hx (by simp [_root_.gradient, he])
    refine (kg.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx he
    exact hx (by simp [indicator,fieldDiv,divOp,he])

theorem frontier_core (oi : i.Outward (core i.R i.z)) :
    frontier (core i.R i.z) ⊆ range i.toTestFace.map := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  rw [frontier,op.interior_eq,i.closure_core_eq oi]
  exact fun _ h => h.1.resolve_left h.2

theorem frontier_exterior (oi : i.Outward (core i.R i.z)) :
    frontier (core i.R i.z)ᶜ ⊆ range i.toTestFace.map := by
  rw [frontier_compl]
  exact frontier_core oi

theorem frontier_shell (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z)) :
    frontier (core o.R o.z \ core i.R i.z) ⊆ range i.toTestFace.map ∪ range o.toTestFace.map := by
  rw [sdiff_eq]
  intro x hx
  rcases frontier_inter_subset _ _ hx with h | h
  · exact Or.inr (frontier_core oo h.1)
  · exact Or.inl (frontier_exterior oi h.2)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
