/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCartesian
public import PlasmaLean.Design.CircularWallTubeJac
public import PlasmaLean.Design.CircularWallTubeInjective

/-! # Uniform control of the volume factor on a normal collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem cart_preserves : MeasurePreserving cartEquiv volume volume := by
  obtain ⟨e,p,h⟩ := cart_equiv
  have eq : e = cartEquiv := ContinuousLinearEquiv.ext (funext h)
  exact eq ▸ p

namespace CurvedFace
variable (i : CurvedFace)

def factorAt (p : BoxPoint) := boxJac cartEquiv i.tube p / i.area p.2

theorem factor_zero (q : Plane) : i.factorAt (0,q) = 1 := by
  have dc : fderiv ℝ cartBox (0,q) = cartEquiv.toContinuousLinearMap :=
    cartEquiv.hasFDerivAt.fderiv
  have a : boxJac cartEquiv cartBox (0,q) = 1 := by
    unfold boxJac
    rw [dc,show cartEquiv.symm.toContinuousLinearMap.comp cartEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ BoxPoint from ContinuousLinearMap.ext fun _ =>
        cartEquiv.symm_apply_apply _]
    change |(LinearMap.id : BoxPoint →ₗ[ℝ] BoxPoint).det| = _
    rw [LinearMap.det_id,abs_one]
  unfold factorAt
  rw [i.tube_jac i.normal_analytic,a,one_mul]
  exact div_self (jac_positive i.toClockFace q).ne'

theorem jac_continuous : Continuous (boxJac cartEquiv i.tube) := by
  have d := (i.tube_analytic i.normal_analytic).fderiv.continuous
  exact (ContinuousLinearMap.continuous_det.comp
    ((continuous_const (y := cartEquiv.symm.toContinuousLinearMap)).clm_comp d)).abs

theorem factor_cont : Continuous i.factorAt :=
  i.jac_continuous.div ((jac_cont i.toClockFace).comp continuous_snd)
    (fun p => (jac_positive i.toClockFace p.2).ne')

theorem collar_bounds : ∃ δ : ℝ, 0 < δ ∧ InjOn i.tube (Ioo (-δ) δ ×ˢ angularOpen) ∧
    ∀ r : ℝ, |r| < δ → ∀ q ∈ angularCell, i.factorAt (r,q) ∈ Ioo (1/2) 2 := by
  obtain ⟨d,pd,inj⟩ := i.tube_injective
  have sub : ({0} : Set ℝ) ×ˢ angularCell ⊆ i.factorAt ⁻¹' Ioo (1/2) 2 := by
    rintro ⟨r,q⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    rw [mem_preimage,i.factor_zero]
    norm_num
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨u,v,ou,_,hu,hv,inc⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_Ioo.preimage i.factor_cont) sub
  obtain ⟨a,pa,sa⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton _)))
  refine ⟨min d a,lt_min pd pa,inj.mono (prod_mono
    (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) Subset.rfl),?_⟩
  intro r hr q hq
  exact inc ⟨sa (by simpa [mem_ball,Real.dist_eq] using (lt_min_iff.mp hr).2),hv hq⟩

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
