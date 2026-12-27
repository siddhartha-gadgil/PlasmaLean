/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoInventoryInterfaces
public import PlasmaLean.Design.CircularMovingGraphRelColumnPaired

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

abbrev Pair := ℝ × Y × Y
def law (T : ℝ) := (volume.restrict (Ioc 0 T)).prod (volume : Measure (Y × Y))

def J (η : ℝ) (x : Y) : ℝ :=
  (ball (0:Y) η).indicator (fun _ => (volume.real (ball (0:Y) η))⁻¹) x

theorem J_meas (η : ℝ) : Measurable (J η) :=
  measurable_const.indicator measurableSet_ball

theorem J_pos (η : ℝ) (x : Y) : 0 ≤ J η x :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem J_neg (η : ℝ) (x : Y) : J η (-x) = J η x := by
  simp [J,indicator]

theorem J_one {η : ℝ} (p : 0 < η) :
    Integrable (J η) ∧ (∫ x, J η x) = 1 := by
  refine ⟨(integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball,?_⟩
  unfold J
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  exact mul_inv_cancel₀ (ENNReal.toReal_pos (measure_ball_pos volume (0:Y) p).ne' measure_ball_lt_top.ne).ne'

def left (z : Pair) : Front.Phase := ((z.1,z.2.1.1),z.2.1.2)
def right (z : Pair) : Front.Phase := ((z.1,z.2.2.1),z.2.2.2)
def kernel (η : ℝ) (z : Pair) := J η (z.2.2-z.2.1)

def inside (R : ℝ) (f : Front.Phase → ℝ) (z : Front.Phase) :=
  if ‖z.2‖ < R then f z else 0

variable {T R η : ℝ} {f : Front.Phase → ℝ}

theorem extended (i : Integrable f (Front.region T R)) :
    Integrable (fun z : ℝ × Y => inside R f ((z.1,z.2.1),z.2.2))
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    (∫ z : ℝ × Y, inside R f ((z.1,z.2.1),z.2.2)
      ∂(volume.restrict (Ioc 0 T)).prod volume) = ∫ x, f x ∂Front.region T R := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  let S : Set Front.Phase := univ ×ˢ ball (0:Space) R
  have h : Front.region T R = ((Planar.slab T).prod (volume : Measure Space)).restrict S := by
    unfold S
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  have e : inside R f = S.indicator f := by ext x; simp [inside,S,indicator]
  have m : MeasurableSet S := (isOpen_univ.prod isOpen_ball).measurableSet
  rw [h] at i ⊢
  have j := (measurePreserving_prodAssoc (volume.restrict (Ioc 0 T))
    (volume : Measure ℝ) (volume : Measure Space)).symm MeasurableEquiv.prodAssoc
  rw [e]
  exact ⟨j.integrable_comp_of_integrable (IntegrableOn.integrable_indicator i m),
    (j.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding _).trans
      (integral_indicator m)⟩

theorem lift (i : Integrable f (Front.region T R)) (p : 0 < η) :
    let A := fun z => inside R f (left z) * kernel η z
    Integrable A (law T) ∧ (∫ z, A z ∂law T) = ∫ x, f x ∂Front.region T R := by
  intro A
  obtain ⟨g,h⟩ := extended i
  obtain ⟨j,d⟩ := J_one p
  let M := volume.restrict (Ioc (0:ℝ) T)
  let a : Pair → (ℝ × Y) × Y := fun z => ((z.1,z.2.1),z.2.2-z.2.1)
  have w : MeasurePreserving a (law T) ((M.prod volume).prod volume) :=
    ((measurePreserving_prodAssoc M (volume : Measure Y) (volume : Measure Y)).symm
      MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id M).prod
        (measurePreserving_prod_sub (volume : Measure Y) (volume : Measure Y)))
  have m : MeasurableEmbedding a :=
    ((MeasurableEquiv.prodAssoc (α:=ℝ) (β:=Y) (γ:=Y)).symm.measurableEmbedding).comp
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.shearSubRight Y)).measurableEmbedding
  exact ⟨w.integrable_comp_of_integrable (g.mul_prod j),
    (w.integral_comp m (fun x => inside R f ((x.1.1,x.1.2.1),x.1.2.2) * J η x.2)).trans
      ((integral_prod_mul (μ:=M.prod (volume : Measure Y)) (ν:=(volume : Measure Y)) (fun z => inside R f ((z.1,z.2.1),z.2.2)) (J η)).trans (by rw [h,d,mul_one]))⟩

theorem lift_right (i : Integrable f (Front.region T R)) (p : 0 < η) :
    let A := fun z => inside R f (right z) * kernel η z
    Integrable A (law T) ∧ (∫ z, A z ∂law T) = ∫ x, f x ∂Front.region T R := by
  intro A
  obtain ⟨g,h⟩ := lift i p
  let a : Pair ≃ᵐ Pair := (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm
  have w : MeasurePreserving a (law T) (law T) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have e : A = (fun z => inside R f (left z) * kernel η z) ∘ a := by
    funext z
    change _ * J η (z.2.2-z.2.1) = _ * J η (z.2.1-z.2.2)
    rw [← neg_sub z.2.2,J_neg]
    rfl
  rw [e]
  exact ⟨w.integrable_comp_of_integrable g,(w.integral_comp a.measurableEmbedding _).trans h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
