/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDynamicGroup
public import PlasmaLean.Design.CircularMovingGraphWallScaleForm

/-! # Physical kinetic spaces under dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Dilated

variable {L : ℝ} (pl : 0 < L) {D : Set Space} (md : MeasurableSet D)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

include pl md in
theorem preserves_null :
    QuasiMeasurePreserving (Dilation.back L) (volume.restrict (Dilation.back L ⁻¹' D))
      (volume.restrict D) := by
  have mb : Measurable (Dilation.back L) := by unfold Dilation.back; fun_prop
  refine ⟨mb.aemeasurable,?_⟩
  rw [← Measure.restrict_map mb md]
  unfold Dilation.back
  rw [Measure.map_addHaar_smul volume (inv_ne_zero pl.ne'),Measure.restrict_smul]
  exact Measure.smul_absolutelyContinuous

include pl md in
omit [InnerProductSpace ℝ E] in
theorem mem_back {Z : Space → E} (h : MemLp Z 2 (volume.restrict D)) :
    MemLp (Z ∘ Dilation.back L) 2 (volume.restrict (Dilation.back L ⁻¹' D)) := by
  have mb : Measurable (Dilation.back L) := by unfold Dilation.back; fun_prop
  apply MemLp.comp_of_map _ mb.aemeasurable
  rw [← Measure.restrict_map mb md]
  unfold Dilation.back
  rw [Measure.map_addHaar_smul volume (inv_ne_zero pl.ne'),Measure.restrict_smul]
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- Composition with spatial contraction, including on equivalence classes. -/
def lift : L2box D E →ₗ[ℝ] L2box (Dilation.back L ⁻¹' D) E where
  toFun f := (mem_back pl md (Lp.memLp f)).toLp _
  map_add' f g := by
    refine Eq.trans ?_ ((mem_back pl md (Lp.memLp f)).toLp_add (mem_back pl md (Lp.memLp g)))
    exact MemLp.toLp_congr _ _ ((preserves_null pl md).ae_eq_comp (Lp.coeFn_add f g))
  map_smul' c f := by
    refine Eq.trans ?_ (MemLp.toLp_const_smul c (mem_back pl md (Lp.memLp f)))
    exact MemLp.toLp_congr _ _ ((preserves_null pl md).ae_eq_comp (Lp.coeFn_smul c f))

theorem lift_ae (f : L2box D E) :
    ⇑(lift pl md f) =ᵐ[volume.restrict (Dilation.back L ⁻¹' D)] (⇑f ∘ Dilation.back L) :=
  (mem_back pl md (Lp.memLp f)).coeFn_toLp

theorem lift_sq (f : L2box D E) : ‖lift pl md f‖^2 = L^3 * ‖f‖^2 := by
  have e : ‖f‖^2 = ∫ x in D, ‖f x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp
  rw [e]
  exact (lp_norm (mem_back pl md (Lp.memLp f))).trans
    (Dilation.pull_volume pl md (fun x => ‖f x‖^2))

theorem lift_bijective : Function.Bijective (lift (E := E) pl md) := by
  constructor
  · intro f g e
    have d := lift_sq pl md (f-g)
    rw [map_sub,e,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at d
    have k := (mul_eq_zero.mp d.symm).resolve_left (pow_ne_zero 3 pl.ne')
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp k))
  intro g
  have m := mem_back (inv_pos.mpr pl) (md.preimage (by unfold Dilation.back; fun_prop))
    (Lp.memLp g)
  rw [Dilation.scale_preimage pl] at m
  refine ⟨m.toLp _,Lp.ext ((lift_ae pl md _).trans ?_)⟩
  have e := (preserves_null pl md).ae_eq_comp m.coeFn_toLp
  have h : (⇑g ∘ Dilation.back L⁻¹) ∘ Dilation.back L = ⇑g := by
    funext x
    simp [Dilation.back,smul_inv_smul₀ pl.ne']
  rwa [h] at e

variable [CompleteSpace E]

/-- A genuine equivalence onto the full physical L² space. -/
def field : L2box D E ≃L[ℝ] L2box (Dilation.back L ⁻¹' D) E :=
  ContinuousLinearEquiv.ofBijective ((lift pl md).mkContinuous (√(L^3)) (by
    intro f
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),lift_sq]))
    (LinearMap.ker_eq_bot.mpr (lift_bijective pl md).1)
    (LinearMap.range_eq_top.mpr (lift_bijective pl md).2)

theorem field_sq (f : L2box D E) : ‖field pl md f‖^2 = L^3 * ‖f‖^2 :=
  lift_sq pl md f

theorem field_ae (f : L2box D E) {Z : Space → E} (h : ⇑f =ᵐ[volume.restrict D] Z) :
    ⇑(field pl md f) =ᵐ[volume.restrict (Dilation.back L ⁻¹' D)] (Z ∘ Dilation.back L) :=
  (lift_ae pl md f).trans ((preserves_null pl md).ae_eq_comp h)

variable {K : Set Space} {l : ℝ} {j : Jet K 0}
    {A B G F : Map3} (v : TraceVacuum l j A B G F)

/-- The physical velocity has two independent mass-weighted L² components. -/
abbrev Velocity (L : ℝ) :=
  WithLp 2 (ShellL2 (Dilation.back L ⁻¹' Core v) × ShellL2 (Dilation.back L ⁻¹' Middle v))

def velocity : Dilation.KineticSpace v ≃L[ℝ] Velocity v L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
    (((field pl v.dom.oi.measurableSet).prodCongr
      (field pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet))).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm)

theorem velocity_fst (z : Dilation.KineticSpace v) :
    (velocity pl v z).fst = field pl v.dom.oi.measurableSet z.fst := rfl

theorem velocity_snd (z : Dilation.KineticSpace v) :
    (velocity pl v z).snd = field pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)
      z.snd := rfl

theorem velocity_sq (z : Dilation.KineticSpace v) :
    ‖velocity pl v z‖^2 = L^3 * ‖z‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,velocity_fst,velocity_snd,field_sq,field_sq,
    WithLp.prod_norm_sq_eq_of_L2 z,mul_add]

end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
