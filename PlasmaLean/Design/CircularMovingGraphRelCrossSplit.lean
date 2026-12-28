/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossBounds

/-! # Subdivide either one-sided boundary strip -/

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


namespace Grey


namespace Aperture

variable {D : Set Space} {C H r : ℝ} {v w : Space} {f : Space → ℝ}

def edge (D : Set Space) (out : Bool) (w : Space) :=
  if out then shift D w \ D else D \ shift D w

variable {out : Bool} {a b : Space}

theorem edge_meas (md : MeasurableSet D) (out : Bool) (w : Space) :
    MeasurableSet (edge D out w) := by
  unfold edge
  split
  · exact (measurable md w).diff md
  exact md.diff (measurable md w)

theorem edge_size (pc : 0 < C) (k : LayerBound D C) (out : Bool)
    (hr : r ∈ Ioc (0:ℝ) 1) (small : ‖w‖ < r) :
    volume.real (edge D out w) ≤ C*r := by
  obtain ⟨l,j⟩ := strip_size pc k hr small
  unfold edge
  split
  · exact l
  exact j

theorem edge_near (hw : ‖w‖ < 1) :
    edge D out w ⊆ thickening 1 D := by
  intro z hz
  unfold edge at hz
  split at hz
  · exact mem_thickening_iff.mpr ⟨z-w,hz.1,by simpa [dist_eq_norm] using hw⟩
  exact mem_thickening_iff.mpr ⟨z,hz.1,by simp⟩

/-- A crossing in one large step must already occur in some
substep, even if there are reversals. -/
theorem subdivide (D : Set Space) (out : Bool) (a b : Space) :
    edge D out (a+b) ⊆ edge D out a ∪ shift (edge D out b) a := by
  intro z hz
  cases out <;> simp only [edge,Bool.false_eq_true,ite_false,ite_true,mem_union,
    Set.mem_sdiff,shift,mem_preimage,← sub_sub] at hz ⊢ <;> tauto

theorem cover_integral {A B S : Set Space} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (i : IntegrableOn f A) (j : IntegrableOn f B)
    (p : ∀ z, 0 ≤ f z) (sub : S ⊆ A ∪ B) :
    (∫ z in S, f z) ≤ (∫ z in A, f z) + ∫ z in B, f z := by
  have k : S ⊆ A ∪ (B \ A) := by grind
  have u : Disjoint A (B \ A) := disjoint_sdiff_right
  have v := j.mono_set (sdiff_subset : B \ A ⊆ B)
  have l := setIntegral_mono_set (i.union v) (ae_of_all _ p) (Eventually.of_forall k)
  rw [setIntegral_union u (mb.diff ma) i v] at l
  exact l.trans (add_le_add_right
    (setIntegral_mono_set j (ae_of_all _ p) (Eventually.of_forall sdiff_subset)) _)

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
