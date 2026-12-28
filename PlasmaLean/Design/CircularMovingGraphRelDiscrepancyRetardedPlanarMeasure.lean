/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedPlanar

/-! # Section integration after the oblique change of coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet
variable (c : Coordinates) {t R : ℝ} {D : Set Space}

theorem slab_finite (t : ℝ) : SFinite (Planar.slab t) := by
  unfold Planar.slab
  infer_instance

attribute [local instance] slab_finite

def xt : Spacetime ≃ᵐ Cone.Tangent × ℝ × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv.trans
    (((MeasurableEquiv.refl ℝ).prodCongr c.frame).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
          MeasurableEquiv.prodAssoc)))

theorem xt_preserving (t : ℝ) : MeasurePreserving (xt c) (region t univ)
    (volume.prod (Planar.slab t)) := by
  have m := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=t)).prod (MeasurableSet.univ (α:=Space)))
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc] at m
  let μ := volume.restrict (Ioc 0 t)
  exact (measurePreserving_prodAssoc volume μ volume).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
      (((measurePreserving_prodAssoc μ volume volume).symm _).comp
        (((MeasurePreserving.id μ).prod c.frame_preserving).comp m)))

def xpt : XP ≃ᵐ Cone.Tangent × (ℝ × ℝ) × Space :=
  ((xt c).prodCongr c.O.toMeasurableEquiv).trans MeasurableEquiv.prodAssoc

theorem xpt_preserving (t R : ℝ) : MeasurePreserving (xpt c) (phaseMeasure t R univ)
    (volume.prod ((Planar.slab t).prod (volume.restrict (closedBall 0 R)))) := by
  have d := c.O.measurePreserving.restrict_preimage
    (measurableSet_closedBall (x:=(0:Space)) (ε:=R))
  have e : c.O ⁻¹' closedBall 0 R = closedBall 0 R := by ext; simp
  rw [e] at d
  exact (measurePreserving_prodAssoc _ _ _).comp ((xt_preserving c t).prod d)

theorem lift_integral (h : MeasurableSet D) {H : XP → ℝ}
    (hi : Integrable H (phaseMeasure t R D))
    (hz : ∀ y : XP, y.1.fst ∈ Ioo 0 t → y.1.snd ∉ D → H y = 0) :
    let J := fun z : (ℝ × ℝ) × Space =>
      ∫ v, H (WithLp.toLp 2 (slice c z.1 v),c.O.symm z.2)
    Integrable J ((Planar.slab t).prod (volume.restrict (closedBall 0 R))) ∧
    (∫ y, H y ∂phaseMeasure t R D) = ∫ z, J z ∂(Planar.slab t).prod
      (volume.restrict (closedBall 0 R)) := by
  let U : Set XP := Prod.fst ⁻¹' sectionSet t D
  have m : MeasurableSet U := (section_meas t h).preimage measurable_fst
  have eq : (phaseMeasure t R univ).restrict U = phaseMeasure t R D := by
    have sub : sectionSet t D ⊆ sectionSet t univ := fun _ q => ⟨q.1,trivial⟩
    rw [show U = sectionSet t D ×ˢ (univ : Set Space) from prod_univ.symm,
      phaseMeasure,sectionMeasure,← Measure.prod_restrict,Measure.restrict_univ,
      Measure.restrict_restrict (section_meas t h),inter_eq_left.mpr sub]
  have off : ∀ᵐ y ∂phaseMeasure t R univ, y ∉ U → H y = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (section_meas t MeasurableSet.univ))] with y a b
    exact hz _ a.1 (fun g => b ⟨a.1,g⟩)
  rw [← eq] at hi ⊢
  have j : Integrable H (phaseMeasure t R univ) := by
    apply ((integrable_indicator_iff m).mpr hi).congr
    filter_upwards [off] with y o
    by_cases u : y ∈ U
    · exact indicator_of_mem u _
    exact (indicator_of_notMem u _).trans (o u).symm
  have mp := (xpt_preserving c t R).symm (xpt c)
  have b := (mp.integrable_comp_emb (xpt c).symm.measurableEmbedding).mpr j
  refine ⟨b.integral_prod_right,?_⟩
  rw [← integral_restricted m off,← mp.integral_comp (xpt c).symm.measurableEmbedding H]
  exact integral_prod_symm _ b
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
