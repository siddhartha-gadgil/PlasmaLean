/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallDriftFlow

/-! # A tangential flow preserving the moved interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace NNReal
namespace WallPath
open Fields.QSRank


variable (P : _root_.Flow ℝ Space)

theorem flow_positive (cp : ContDiff ℝ 2 (Function.uncurry P)) (t : ℝ) (x : Space) :
    0 < (fderiv ℝ (P t) x).det := by
  let d (u : ℝ) := (fderiv ℝ (P u) x).det
  have c : Continuous d := ContinuousLinearMap.continuous_det.comp
    (cp.fderiv (contDiff_const (c := x)) (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuous
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  have z : d 0 = 1 := by unfold d; rw [P.map_zero,fderiv_id,di]
  by_contra! ht
  obtain ⟨u,hu⟩ := intermediate_value_univ t 0 c
    (show (0:ℝ) ∈ Icc (d t) (d 0) from ⟨ht,by rw [z]; norm_num⟩)
  have reg (s) : ContDiff ℝ 2 (P s) := cp.comp (contDiff_const.prodMk contDiff_id)
  have h : P (-u) ∘ P u = id := by
    funext y
    rw [Function.comp_apply,← P.map_add,neg_add_cancel,P.map_zero_apply,id_eq]
  have a := fderiv_comp x ((reg (-u)).differentiable (by norm_num) _)
    ((reg u).differentiable (by norm_num) _)
  rw [h,fderiv_id] at a
  have hc : ((fderiv ℝ (P (-u)) (P u x)).comp (fderiv ℝ (P u) x)).det =
      (fderiv ℝ (P (-u)) (P u x)).det * d u := LinearMap.det_comp _ _
  rw [← a,di,hu,mul_zero] at hc
  exact one_ne_zero hc

theorem flow_core (cp : ContDiff ℝ 2 (Function.uncurry P))
    {R z : ℝ → ℝ → ℝ}
    (m : ∀ t, MapsTo (P t) (range (torusMap R z)) (range (torusMap R z))) (t : ℝ) :
    P t '' core R z = core R z := by
  have keep (s : ℝ) : MapsTo (P s) (core R z) (core R z) := by
    intro x hx
    have c : Continuous (fun u => P u x) := cp.continuous.comp (continuous_id.prodMk continuous_const)
    have j := ((convex_univ : Convex ℝ (univ : Set ℝ)).isPathConnected
      univ_nonempty |>.joinedIn 0 trivial s trivial).map c.continuousOn
    rw [P.map_zero_apply] at j
    apply JoinedIn.trans hx
    apply j.mono
    rintro _ ⟨a,_,rfl⟩ bad
    have hm := m (-a) bad
    rw [← P.map_add,neg_add_cancel,P.map_zero_apply] at hm
    exact pathComponentIn_subset hx hm
  refine Subset.antisymm (image_subset_iff.mpr (keep t)) ?_
  intro x hx
  exact ⟨_,keep (-t) hx,by rw [← P.map_add,add_neg_cancel,P.map_zero_apply]⟩

theorem compact_flow {Z : Space → Space} (cz : ContDiff ℝ 2 Z) (kz : HasCompactSupport Z) :
    ∃ P : _root_.Flow ℝ Space, ContDiff ℝ 2 (Function.uncurry P) ∧
      ∀ x, HasDerivAt (fun s => P s x) (Z x) 0 := by
  obtain ⟨C,h⟩ := (kz.fderiv ℝ).exists_bound_of_continuous (cz.continuous_fderiv (by norm_num))
  have lip : LipschitzWith ⟨C,(norm_nonneg _).trans (h 0)⟩ Z :=
    lipschitzWith_of_nnNorm_fderiv_le (cz.differentiable (by norm_num)) (fun x => h x)
  have sm := TauCeti.contDiff_flowOfLipschitz 1 Z lip (by norm_num; exact cz)
  refine ⟨TauCeti.flowOfLipschitz Z lip,by norm_num at sm; exact sm,?_⟩
  intro x
  have d := TauCeti.hasDerivAt_flowOfLipschitz lip x 0
  rw [(_root_.Flow.map_zero_apply _ x)] at d
  exact d

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
