/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalL2

/-! # Weak graph derivatives in all directions up to the boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

/-- Interior distributional derivative represented by a field square integrable on
every compact window, including windows touching the boundary. -/
def EnergyDerivative (U : Set Space) (f : Space → ℝ) (T : Space) : Prop :=
  ∃ g : Space → ℝ, (∀ K : Set Space, IsCompact K → MemLp g 2 (volume.restrict (U ∩ K))) ∧
    ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ φ x T * f x) = -(∫ x in U, φ x * g x)

/-- The two tangential components have strong L² weak derivatives in every direction. -/
theorem contraction_derivative (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    {v w : gradientSpace U} (h : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (T : Space) : EnergyDerivative U (fun x => ⟪P.generator x,v.val x⟫) T := by
  refine ⟨fun x => ⟪T,w.val x⟫,fun K cp => row_mem cp continuous_const w,?_⟩
  intro φ c k sub
  let Y := fun x => φ x • T
  have s : tsupport Y ⊆ U := by
    refine Subset.trans (closure_mono ?_) sub
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [Y,hx]
  have cs : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  have cy : ContDiff ℝ 1 Y := cs.smul contDiff_const
  have ky : HasCompactSupport Y := show HasCompactSupport (φ • fun _ => T) from k.smul_right
  have e (x) : fieldDiv Y x = fderiv ℝ φ x T := by
    unfold Y
    rw [fieldDiv_smul (cs.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp [fieldDiv,divOp,QSRank.along]
  have r := P.weak_contraction mu inv cy ky s h
  simp_rw [e] at r
  simp only [Y,real_inner_smul_left] at r
  rw [r,neg_neg]

/-- The third component is a conormal flux rather than a normal component of the
unknown. Ellipticity is used only when changing back to a Cartesian frame. -/
theorem conormal_derivative (Q : AmbientShift) (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    {A : Space → Space →L[ℝ] Space} {g : Space → ℝ} {v w z : gradientSpace U}
    (ca : ContDiff ℝ 1 A) (cg : Continuous g) (div : WeakDiv A g v)
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (hz : HasDerivAt (fun t => Q.pullGradient U t v) z 0)
    (T : Space) : EnergyDerivative U (fun x => ⟪P.angularNormal Q x,A x (v.val x)⟫) T :=
  ⟨_,fun _ cp => P.fluxRate_mem Q T cp ca cg v w z,
    fun _ c k sub => P.weak_flux Q T mu inv inq ca cg div hw hz c k sub⟩

end AmbientShift

namespace GraphMetric

open AmbientShift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {U L Ω : Set Space} {B : Space → Space}

/-- A compact C¹ representative of the volume source gives a continuous weak
divergence for the metric flux. -/
theorem correction_div (mu : MeasurableSet U) {t : X} {v : gradientSpace U}
    (sol : WeakCorrection D U B t v)
    {F : Space → Space} (cf : ContDiff ℝ 1 F) (kf : HasCompactSupport F)
    (ef : ∀ x ∈ U, F x = B x - metric D t x (B x)) :
    WeakDiv (metric D t) (fieldDiv F) v := by
  intro φ c k sub
  let p : potentials := ⟨φ,c,k⟩
  have eq := sol (testMap U p)
  have e : (∫ x in U, ⟪gradient φ x,metric D t x (v.val x)⟫) =
      ∫ x in U, ⟪F x,gradient φ x⟫ := by
    refine Eq.trans ?_ (eq.trans ?_)
    · apply integral_congr_ae
      filter_upwards [testVector_ae U p] with x hx
      change _ = ⟪_,(testVector U p).val x⟫
      rw [hx,real_inner_comm]
    · apply integral_congr_ae
      filter_upwards [testVector_ae U p,ae_restrict_mem mu] with x hx hy
      change ⟪_,(testVector U p).val x⟫ = _
      rw [hx,ef x hy]
  have zero (x) (hx : x ∉ U) : x ∉ tsupport φ := mt (@sub x) hx
  have h := interior_test cf kf (U := univ) (subset_univ _) p
  rw [setIntegral_univ] at h
  rw [e,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have a := notMem_tsupport_iff_eventuallyEq.mp (zero x hx)
    simp [_root_.gradient,a.fderiv_eq,Pi.zero_def]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (zero x hx)])]
  exact h

/-- Recovery of the tangential and conormal first-order quantities near a boundary.
The normal flux is recovered from divergence, the two tangential contractions
from closedness. The proof requires no a priori pointwise values on the boundary. -/
theorem correction_derivatives (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0)
    (mu : MeasurableSet U) (op : IsOpen Ω) (sub : closure U ∩ L ⊆ Ω)
    (cb : ContDiffOn ℝ 1 B Ω) :
    ∀ᶠ t in 𝓝 (0:X), ∀ v : gradientSpace U, WeakCorrection D U B t v →
      ∀ P Q : AmbientShift, (∀ s, P.move s '' U = U) → (∀ s, Q.move s '' U = U) →
        ∀ T : Space, EnergyDerivative U (fun x => ⟪P.generator x,v.val x⟫) T ∧
          EnergyDerivative U (fun x => ⟪Q.generator x,v.val x⟫) T ∧
          EnergyDerivative U (fun x => ⟪P.angularNormal Q x,metric D t x (v.val x)⟫) T := by
  filter_upwards [correction_one D cp sm fix mu op sub cb,metric_spatial D cp sm fix 1]
    with t h mt v sol P Q inv inq T
  have ct : ContDiff ℝ 2 (D t) := sm.comp (contDiff_const.prodMk contDiff_id)
  have ca : ContDiff ℝ 1 (metric D t) := by simpa using mt (by norm_num; exact ct)
  obtain ⟨F,cf,kf,ef⟩ := local_source D cp fix op sub (n := 1) (by simpa using cb)
    (t := t) (by simpa using ca)
  have cF : ContDiff ℝ 1 F := by simpa using cf
  have div := correction_div D mu sol cF kf ef
  have hw := ((h v sol P inv).differentiable one_ne_zero 0).hasDerivAt
  have hz := ((h v sol Q inq).differentiable one_ne_zero 0).hasDerivAt
  exact ⟨P.contraction_derivative mu inv hw T,Q.contraction_derivative mu inq hz T,
    P.conormal_derivative Q mu inv inq ca (continuous_fieldDiv cF) div hw hz T⟩

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
