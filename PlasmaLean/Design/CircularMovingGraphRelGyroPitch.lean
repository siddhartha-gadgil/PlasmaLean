/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroObstruction
public import PlasmaLean.Design.CircularMovingGraphRelRadialProfile

/-! # Isotropic pitch factor for the complete momentum distribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro


open Kernel

variable {m cap : ℝ} (p : Profile m cap)

def second (u : Space) := ∫ v, ⟪u,v⟫^2 ∂p.law

theorem second_integrable (hm : 0 < m) (u : Space) :
    Integrable (fun v => ⟪u,v⟫^2) p.law := by
  refine .of_bound (by fun_prop) ((‖u‖*(m+cap))^2) ?_
  filter_upwards [p.support] with v hv
  rw [norm_pow,Real.norm_eq_abs]
  gcongr
  exact (abs_real_inner_le_norm u v).trans
    (mul_le_mul_of_nonneg_left ((shell_bounds hm v).1.trans (add_le_add le_rfl hv.2))
      (norm_nonneg _))

theorem second_rotate (hm : 0 < m) (u : Space) {e : Space} (he : ‖e‖ = 1) :
    second p u = ‖u‖^2 * second p e := by
  have r : ‖u‖ = ‖‖u‖ • e‖ := by rw [norm_smul,he,mul_one,norm_norm]
  let T := (ℝ ∙ (u-‖u‖ • e))ᗮ.reflection
  have h := ((profile_law p hm).spherical T).integral_comp T.toHomeomorph.measurableEmbedding
    (fun v => ⟪T u,v⟫^2)
  simp only [T.inner_map_map] at h
  have t : T u = ‖u‖ • e := Submodule.reflection_sub r
  rw [t] at h
  simp only [real_inner_smul_left,mul_pow,integral_const_mul] at h
  exact h

theorem second_eq (hm : 0 < m) (B : Space) :
    second p B = ‖B‖^2 * (∫ v, ‖v‖^2 ∂p.law) / 3 := by
  let b : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun _ _
  have trace : ∑ i, second p (b i) = ∫ v, ‖v‖^2 ∂p.law := by
    unfold second
    rw [← integral_finsetSum _ (fun i _ => second_integrable p hm (b i))]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner v v]
    simp only [real_inner_comm _ v,pow_two]
  have h := b.norm_eq_one 0
  have e (i) : second p (b i) = second p (b 0) := by
    rw [second_rotate p hm _ h,b.norm_eq_one,one_pow,one_mul]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at trace
  rw [second_rotate p hm _ h,← trace]
  push_cast
  ring

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
