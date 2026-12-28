/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRotateAction

/-! # Change of variables between physical sections and iterated planar integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change Column.Sheet Wedge.Remove
open Average (Spacetime)
open scoped ENNReal ContDiff

variable (c : Coordinates) {A R : ℝ} {K : Set Space} {φ : Weight}

def physical (K : Set Space) := (position c) ⁻¹' K

def change : XP ≃ᵐ Domain :=
  unpack.trans (frame c).toMeasurableEquiv

theorem preserves (A : ℝ) (k : MeasurableSet K) :
    MeasurePreserving (change c) (sectionMeasure A (physical c K) univ) (Wedge.Remove.region A K) := by
  have m : MeasurePreserving (position c) volume volume :=
    c.O.measurePreserving.comp (measurePreserving_sub_right volume c.origin)
  have q := unpack_preserving A (k.preimage (position c).continuous.measurable)
    (K:=(univ : Set Space))
  rw [Coordinates.localZone,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.restrict_univ] at q
  exact ((MeasurePreserving.id (volume.restrict (Ioc 0 A))).prod
    ((m.restrict_preimage k).prod c.O.measurePreserving)).comp q

theorem iterated_transfer (k : MeasurableSet K) {f : Domain → ℝ}
    (i : Integrable f (Wedge.Remove.region A K)) (h : ∀ z, z.2.2 ∉ closedBall (0:Space) R → f z = 0) :
    Integrable (fun y => f (change c y)) (sectionMeasure A (physical c K) (closedBall 0 R)) ∧
    (∫ y, f (change c y) ∂sectionMeasure A (physical c K) (closedBall 0 R)) =
      iterated A K f := by
  have q := preserves c A k
  have u := section_extend (F:=fun y => f (change c y)) (A:=A) (D:=physical c K)
    (measurableSet_closedBall (x:=(0:Space)) (ε:=R)) (subset_univ _) (by
      filter_upwards with y e
      exact h _ (by change c.O y.2 ∉ closedBall (0:Space) R; simpa using e))
  rw [iterated_eq i]
  exact ⟨u.1.mpr ((q.integrable_comp_emb (change c).measurableEmbedding).mpr i),
    u.2.trans (q.integral_comp (change c).measurableEmbedding f)⟩

theorem action_off (angle : ℝ → ℝ) (V : Domain → Point) {f : Domain → ℝ}
    (h : ∀ z, f z ≠ 0 → ‖z.2.2‖ < R) (z : Domain)
    (m : z.2.2 ∉ closedBall (0:Space) R) :
    Wedge.Remove.action V (diffusive angle) f z = 0 ∧ f z = 0 ∧ grad f z = 0 := by
  have o : z ∉ tsupport f := by
    have s : tsupport f ⊆ proj ⁻¹' closedBall (0:Space) R :=
      closure_minimal (fun x e => mem_closedBall_zero_iff.mpr (h x e).le)
        (isClosed_closedBall.preimage proj.continuous)
    exact fun e => m (s e)
  have u : f =ᶠ[𝓝 z] (0 : Domain → ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds o] with p e
    exact image_eq_zero_of_notMem_tsupport e
  have b := fderiv_of_notMem_tsupport ℝ o
  refine ⟨?_,image_eq_zero_of_notMem_tsupport o,by simp [grad,b]⟩
  rw [Wedge.Remove.action,diffusive,Coordinates.lap_local u]
  simp [b,AngleTest.lap,AngleTest.curve,sliceP,Function.comp_def]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
