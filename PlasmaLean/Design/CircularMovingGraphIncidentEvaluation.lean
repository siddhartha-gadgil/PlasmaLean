/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentNeumannOperator

/-! # Pointwise observation of continuous representatives of finite-energy fields -/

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
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

open Fields.QSRank CoilControl.Newtonian Newtonian.Smooth

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Restricting to a compact window upgrades a continuous representative of
a bounded gradient-space operator to a bounded map in the uniform norm. -/
theorem incident_window {U D : Set Space} (op : IsOpen D) (sub : D ⊆ U)
    (cp : IsCompact (closure D)) (T : G →L[ℝ] gradientSpace U)
    (W : G → Space → Space) (c : ∀ g, Continuous (W g))
    (a : ∀ g, W g =ᵐ[volume.restrict U] (T g).val) :
    let _ := isCompact_iff_compactSpace.mp cp
    ∃ A : G →L[ℝ] C(↥(closure D), Space), ∀ g x, A g x = W g x := by
  classical
  intro inst
  have lift {f g : Space → Space} (cf : ContinuousOn f (closure D))
      (cg : ContinuousOn g (closure D)) (h : f =ᵐ[volume.restrict D] g) :
      EqOn f g (closure D) :=
    (Measure.eqOn_open_of_ae_eq h op (cf.mono subset_closure) (cg.mono subset_closure)).of_subset_closure
      cf cg subset_closure Subset.rfl
  have small := ae_mono (Measure.restrict_mono sub (le_refl volume))
  let A : G →ₗ[ℝ] C(↥(closure D), Space) := {
    toFun := fun g => ⟨_,(c g).comp continuous_subtypeVal⟩
    map_add' := fun g h => by
      apply ContinuousMap.ext
      intro x
      refine lift (c (g+h)).continuousOn ((c g).add (c h)).continuousOn ?_ x.property
      apply Filter.Eventually.filter_mono small
      filter_upwards [a (g+h),a g,a h,Lp.coeFn_add (T g).val (T h).val] with y s e f t
      rw [s,Pi.add_apply,e,f,map_add]
      exact t
    map_smul' := fun r g => by
      apply ContinuousMap.ext
      intro x
      refine lift (c (r • g)).continuousOn (continuous_const.smul (c g)).continuousOn ?_ x.property
      apply Filter.Eventually.filter_mono small
      filter_upwards [a (r • g),a g,Lp.coeFn_smul r (T g).val] with y s e t
      change W (r • g) y = r • W g y
      rw [s,e,map_smul]
      exact t }
  have ca : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro v g y hv hy
    obtain ⟨m,hm,am⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((gradientSpace U).subtypeL.comp T).continuous.tendsto g |>.comp hv)).exists_seq_tendsto_ae
    let Y (x : Space) := if h : x ∈ closure D then y ⟨x,h⟩ else 0
    have val (x) (hx : x ∈ closure D) : Y x = y ⟨x,hx⟩ := dite_eq_left hx
    have cy : ContinuousOn Y (closure D) := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [show (closure D).domRestrict Y = ⇑y from funext fun x => val x x.property]
      exact y.continuous
    have eq : EqOn Y (W g) (closure D) := by
      apply lift cy (c g).continuousOn
      filter_upwards [ae_restrict_mem op.measurableSet,am.filter_mono small,
        (a g).filter_mono small,(ae_all_iff.mpr fun j => a (v j)).filter_mono small]
        with x hx ax eg ev
      let z : ↥(closure D) := ⟨x,subset_closure hx⟩
      have p := ((ContinuousMap.evalCLM ℝ (M := Space) z).continuous.tendsto _).comp
        (hy.comp hm.tendsto_atTop)
      rw [val x z.property,eg]
      exact tendsto_nhds_unique (p.congr' (.of_forall fun j => ev (m j))) ax
    exact ContinuousMap.ext fun x => (val x x.property).symm.trans (eq x.property)
  exact ⟨⟨A,ca⟩,fun _ _ => rfl⟩

/-- Every interior point and every limit of interior points admits a bounded
linear observation of the chosen continuous representative. -/
theorem incident_evaluation {U : Set Space} (T : G →L[ℝ] gradientSpace U)
    (W : G → Space → Space) (c : ∀ g, Continuous (W g))
    (a : ∀ g, W g =ᵐ[volume.restrict U] (T g).val)
    (x : Space) (hx : x ∈ closure (interior U)) :
    ∃ R : G →L[ℝ] Space, ∀ g, R g = W g x := by
  let D := interior U ∩ ball x 1
  have cp : IsCompact (closure D) :=
    (isCompact_closedBall x 1).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  have mem : x ∈ closure D := by
    apply _root_.mem_closure_iff.mpr
    intro s hs e
    obtain ⟨z,⟨sz,bz⟩,uz⟩ := _root_.mem_closure_iff.mp hx (s ∩ ball x 1)
      (hs.inter isOpen_ball) ⟨e,mem_ball_self zero_lt_one⟩
    exact ⟨z,sz,uz,bz⟩
  let _ := isCompact_iff_compactSpace.mp cp
  obtain ⟨A,hA⟩ := incident_window (isOpen_interior.inter isOpen_ball)
    (inter_subset_left.trans interior_subset) cp T W c a
  exact ⟨(ContinuousMap.evalCLM ℝ (⟨x,mem⟩ : ↥(closure D))).comp A,fun g => hA g ⟨x,mem⟩⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
