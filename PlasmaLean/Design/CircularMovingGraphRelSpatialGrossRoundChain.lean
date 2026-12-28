/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossBall

/-! # Strict volume selection with a continuum of anchors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross
open Real

variable {u : Space} {R r : ℝ} {X Y A O E : Set Space}

def Round (u : Space) (R : ℝ) (D : Set Space) : Prop :=
  ∃ r ∈ Icc (0:ℝ) R, D = ball u r

theorem round_chain (u : Space) (p : 0 < R) :
    Chain ∅ (ball u R) (Round u R) := by
  refine ⟨⟨0,⟨le_rfl,p.le⟩,by simp⟩,⟨R,⟨p.le,le_rfl⟩,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨r,h,rfl⟩
    exact ⟨empty_subset _,ball_subset_ball h.2,regular_ball _ h.1⟩
  · rintro _ _ ⟨r,_,rfl⟩ ⟨s,_,rfl⟩
    exact (le_total r s).imp ball_subset_ball ball_subset_ball
  intro a m
  let f (r : ℝ) := r^3 * (π*4/3)
  have h : a ∈ Icc (f 0) (f R) := by
    simpa [ball_volume u p.le,f] using m
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc p.le
    (show Continuous f by unfold f; fun_prop).continuousOn h
  exact ⟨ball u r,⟨r,hr,rfl⟩,(ball_volume _ hr.1).trans e⟩

def Anchored (u : Space) (R : ℝ) (X Y A O E : Set Space) : Set (Set Space) :=
  {∅,X,Y,A,O,E} ∪ {Z | ∃ r ∈ Ioc (0:ℝ) R, Z = ball u r}

theorem anchor_all (p : 0 < R) (h : volume.real (ball u R) < volume.real X)
    (xy : volume.real X < volume.real Y) (ya : volume.real Y < volume.real A)
    (ao : volume.real A < volume.real O) (oe : volume.real O < volume.real E) :
    InjOn volume.real (Anchored u R X Y A O E) := by
  have w := anchor_injective ((ball_volume_pos u p).trans h) xy ya ao oe
  have neq (Z : Set Space) (m : Z ∈ ({∅,X,Y,A,O,E} : Set (Set Space)))
      (r : ℝ) (j : r ∈ Ioc (0:ℝ) R) : volume.real (ball u r) ≠ volume.real Z := by
    have e := (measureReal_mono (ball_subset_ball j.2) measure_ball_lt_top.ne).trans_lt h
    have l := ball_volume_pos u j.1
    have z : volume.real (∅ : Set Space) = 0 := by simp
    simp only [mem_insert_iff,mem_singleton_iff] at m
    grind
  rintro U (m|⟨r,j,rfl⟩) V (n|⟨s,k,rfl⟩) e
  · exact w m n e
  · exact False.elim (neq _ m _ k e.symm)
  · exact False.elim (neq _ n _ j e)
  rw [ball_volume _ j.1.le,ball_volume _ k.1.le] at e
  have a := mul_right_cancel₀ (by positivity : π*4/3 ≠ 0) e
  have b := (show Odd 3 from by norm_num).strictMono_pow.injective a
  rw [b]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
