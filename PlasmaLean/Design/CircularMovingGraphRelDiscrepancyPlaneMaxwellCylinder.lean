/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellLine
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetChain

/-! # The coordinate cylinder for the planar Maxwell lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}

def strip (T : ℝ) := (volume.restrict (Ioc 0 T)).prod (volume : Measure Space)

def cylinder : (ℝ × Space) ≃ᵐ Tangent × ℝ × ℝ :=
  ((MeasurableEquiv.refl ℝ).prodCongr c.frame).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
        MeasurableEquiv.prodAssoc))

theorem cylinder_preserving (T : ℝ) :
    MeasurePreserving (cylinder c) (strip T) (volume.prod (Planar.slab T)) :=
  (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
      (((measurePreserving_prodAssoc _ _ _).symm _).comp
        ((MeasurePreserving.id _).prod c.frame_preserving)))

theorem cylinder_apply (z : ℝ × Space) :
    cylinder c z = (c.plane z.2,z.1,c.axial z.2) := rfl

theorem cylinder_inv (v : Tangent) (z : ℝ × ℝ) :
    (cylinder c).symm (v,z) = (z.1,c.point v z.2) := rfl

local instance : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance

theorem cylinder_integral {F : ℝ × Space → ℝ} (i : Integrable F (strip T)) :
    (∫ y, F y ∂strip T) =
      ∫ v, ∫ z, F (z.1,c.point v z.2) ∂Planar.slab T := by
  have p := (cylinder_preserving c T).symm (cylinder c)
  rw [← p.integral_comp' F]
  exact integral_prod _ (p.integrable_comp_of_integrable i)

theorem frame_integral {F : Space → ℝ} (i : Integrable F) :
    (∫ x, F x) = ∫ v, ∫ z, F (c.point v z) := by
  have p := c.frame_preserving.symm c.frame
  rw [← p.integral_comp' F]
  exact integral_prod _ (p.integrable_comp_of_integrable i)

theorem axial_point (v : Tangent) (z : ℝ) : c.axial (c.point v z) = z := by
  simp [Coordinates.point,Coordinates.axial,stack_axis]

theorem line_ae {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂Planar.slab T, P z) :
    ∀ᵐ y ∂strip T, P (y.1,c.axial y.2) :=
  (cylinder_preserving c T).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae h)

theorem axis_ae {P : ℝ → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ x : Space, P (c.axial x) :=
  c.frame_preserving.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae h)

def lift (F : ℝ × ℝ → Space) (x : Spacetime) := c.vector F (x.fst,x.snd)

def scalar (F : ℝ × ℝ → ℝ) (x : Spacetime) := F (x.fst,c.axial x.snd)

def trace (F : ℝ → Space) (x : Space) := c.O.symm (F (c.axial x))

theorem section_preserving (T : ℝ) (m : MeasurableSet D) :
    MeasurePreserving (WithLp.ofLp : Spacetime → ℝ × Space)
      (volume.restrict (sectionSet T D))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict D)) := by
  have p := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=T)).prod m)
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc] at p
  exact p

theorem section_formula (m : MeasurableSet D) (F : Spacetime → ℝ)
    (z : ∀ t ∈ Icc 0 T, ∀ x ∉ D, F (WithLp.toLp 2 (t,x)) = 0) :
    (∫ x in sectionSet T D, F x) = ∫ y, F (WithLp.toLp 2 y) ∂strip T := by
  let G := fun y : ℝ × Space => F (WithLp.toLp 2 y)
  have p := section_preserving T m
  refine (p.integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.measurableEmbedding G).trans ?_
  have i : ((volume.restrict (Ioc 0 T)).prod (volume.restrict D)) =
      (strip T).restrict (Prod.snd ⁻¹' D) := by
    rw [strip,← univ_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [i]
  refine (integral_restricted (m.preimage measurable_snd) ?_).symm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=T)))] with y hy
  exact z y.1 (Ioc_subset_Icc_self hy) y.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
