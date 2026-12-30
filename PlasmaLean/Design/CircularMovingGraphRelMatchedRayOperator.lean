/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayWeak

/-! # Splitting the correction before imposing force balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- Dependence on the applied force is through a smooth matrix.
This keeps the smallness of the load in the differentiated estimates. -/
def operator (ψ : Space → ℝ) (v b y : Space) : Space →L[ℝ] Space :=
  (weight ψ y b * ⟪y-b,v⟫) • ContinuousLinearMap.id ℝ Space +
    (weight ψ y b • innerSL ℝ v + ⟪y-b,v⟫ • fderiv ℝ ψ b).smulRight (y-b)

theorem operator_apply (ψ : Space → ℝ) (v b y F : Space) :
    operator ψ v b y F = row ψ F y b v := by
  simp [operator,row,pair,real_inner_comm v F,mul_comm]

variable {ψ : Space → ℝ} {f : Space → Space}

theorem operator_smooth (a : Anchor ψ) :
    ContDiff ℝ ∞ (fun p : Space × Space × Space => operator ψ p.1 p.2.1 p.2.2) := by
  apply contDiff_clm_apply_iff.mpr
  intro F
  simp_rw [operator_apply]
  have u : ContDiff ℝ ∞ (fun p : Space × Space × Space => p.2.2-p.2.1) :=
    contDiff_snd.snd.sub contDiff_snd.fst
  have d : ContDiff ℝ ∞ (fun p : Space × Space × Space => fderiv ℝ ψ p.2.1) :=
    (a.smooth.fderiv_right (by simp)).comp contDiff_snd.fst
  have W : ContDiff ℝ ∞ (fun p : Space × Space × Space => weight ψ p.2.2 p.2.1) :=
    (contDiff_const.mul (a.smooth.comp contDiff_snd.fst)).sub (d.clm_apply u)
  exact ((W.mul (u.inner ℝ contDiff_fst)).smul contDiff_const).add
    (((W.mul (contDiff_const.inner ℝ contDiff_fst)).add
      ((d.clm_apply contDiff_const).mul (u.inner ℝ contDiff_fst))).smul u)

theorem Load.tensor_local (h : Load f) (a : Anchor ψ) (v : Space) :
    Localized (tensor ψ f v) := by
  refine ⟨?_, ⟨_,h.compact.isCompact,?_⟩, ⟨_,a.compact.isCompact,?_⟩⟩
  · have r : ContDiff ℝ ∞ (fun p : Space × Space => (v,p.1,p.2)) :=
      contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
    have d := (operator_smooth a).comp r
    have q : ContDiff ℝ ∞ (fun p : Space × Space => f p.2) := h.smooth.comp contDiff_snd
    unfold Function.uncurry tensor
    simpa only [Function.comp_def,operator_apply] using d.clm_apply q
  · exact fun _ _ hy => vanish_tensor _ _ _ (fun m => hy m.2)
  · exact fun _ _ hb => vanish_tensor _ _ _ (fun m => hb m.1)

theorem Load.potential_local (h : Load f) (a : Anchor ψ) (v : Space) :
    Localized (potential ψ f v) := by
  have d := move_local a h
  have e (b y : Space) : potential ψ f v b y = -⟪move ψ f b y,v⟫ := by
    simp [potential,move,real_inner_smul_left]
  refine ⟨?_, ⟨_,h.compact.isCompact,?_⟩, ⟨_,a.compact.isCompact,?_⟩⟩
  · unfold Function.uncurry
    simp_rw [e]
    exact (d.smooth.inner ℝ contDiff_const).neg
  · intro b y hy
    simp [potential,image_eq_zero_of_notMem_tsupport hy]
  · intro b y hb
    simp [potential,off_scalar y hb]

theorem initial_deposit (a : Anchor ψ) (h : Load f) (v z : Space) :
    mix (potential ψ f v) (0,z) = -⟪deposit ψ f z,v⟫ := by
  have e (y : Space) : potential ψ f v z y = -⟪v,move ψ f z y⟫ := by
    rw [potential,move,real_inner_smul_right,real_inner_comm v (f y)]
    ring
  rw [from_start]
  simp_rw [e]
  rw [integral_neg,integral_inner ((move_local a h).column z),real_inner_comm]
  rfl

def symmetricMap (F : Space → Space) (h : ∀ v w, ⟪F v,w⟫ = ⟪v,F w⟫) :
    Space →ₗ[ℝ] Space where
  toFun := F
  map_add' u v := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left,h,h u,h v,inner_add_left]
  map_smul' c v := by
    apply ext_inner_right ℝ
    intro w
    rw [RingHom.id_apply,real_inner_smul_left,h,h v,real_inner_smul_left]

/-- This part of the stress needs no balance assumption. -/
def moveStress (a : Anchor ψ) (h : Load f) : MatrixField :=
  fun z => symmetricMap (fun v => sweep (tensor ψ f v) z) fun v w =>
    sweep_exchange (h.tensor_local a v) (h.tensor_local a w) z
      (fun b y => row_symmetric ψ (f y) y b v w)

theorem move_solves (a : Anchor ψ) (h : Load f) :
    Solves (moveStress a h) (fun z => f z - deposit ψ f z) where
  smooth v := (h.tensor_local a v).sweep_smooth
  symmetric z v w := sweep_exchange (h.tensor_local a v) (h.tensor_local a w) z
    (fun b y => row_symmetric ψ (f y) y b v w)
  div z v := by
    change fieldDiv (sweep (tensor ψ f v)) z = _
    rw [sweep_div (h.tensor_local a v) (h.potential_local a v) (tensor_paired a f v),
      end_value a,initial_deposit a h,inner_sub_left]
    ring

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
