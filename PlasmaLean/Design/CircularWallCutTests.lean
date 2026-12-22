/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDetect

/-! # Representing the two cut fluxes by closed physical tests -/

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

def CutTests (Q : BoxPoint → Space) (F G : Space → Space) :=
  ClosedTest (Q '' cutBox 1) F ∧ ClosedTest (Q '' cutBox 1) G ∧
    ∀ (B : Space → Space) (W : BoxPoint → BoxPoint), BoxFlux 1 W →
    (∀ p ∈ cutBox 1, fderiv ℝ Q p (W p) = boxJac cartEquiv Q p • B (Q p)) →
    (∫ y in Q '' cutBox 1, inner ℝ (B y) (F y)) = 2*π * firstCut 1 W 0 ∧
    (∫ y in Q '' cutBox 1, inner ℝ (B y) (G y)) = 2*π * secondCut 1 W 0

theorem MatchedSeams.cut_tests {Q : BoxPoint → Space} (m : MatchedSeams Q)
    (cq : ContDiff ℝ 1 Q) (ang : Angles Q) (inj : InjOn Q (openCell 1))
    (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv Q p ≠ 0) :
    ∃ F G, CutTests Q F G := by
  have get (θ : BoxPoint →L[ℝ] ℝ) (hc : Angles (fun p => cos (θ p)))
      (hs : Angles (fun p => sin (θ p))) :
      ∃ F, ClosedTest (Q '' cutBox 1) F ∧ ∀ W, BoxFlux 1 W →
        chartPair 1 F Q W = ∫ p in cutBox 1, θ (W p) := by
    obtain ⟨F,u,c,pu,cu,du⟩ := m.detect cq ang nz θ hc hs
    refine ⟨F,c,?_⟩
    intro W w
    have cont : ContinuousOn (fderiv ℝ u) (cutBox 1) :=
      fun p hp => ((cu p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
    calc
      _ = ∫ p in cutBox 1, fderiv ℝ u p (W p) + θ (W p) :=
        setIntegral_congr_fun (compact_cutBox 1).measurableSet fun p hp => du p hp _
      _ = _ := by
        rw [integral_add ((cont.clm_apply w.cw).integrableOn_compact (compact_cutBox 1))
          ((show ContinuousOn (fun p => θ (W p)) (cutBox 1) from θ.continuous.comp_continuousOn w.cw).integrableOn_compact (compact_cutBox 1)),
          w.test u pu cu,zero_add]
  let S := ContinuousLinearMap.snd ℝ ℝ Plane
  obtain ⟨F,cf,vf⟩ := get ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp S)
    ⟨fun _ x _ => cos_add_two_pi x,fun _ _ _ => rfl⟩
    ⟨fun _ x _ => sin_add_two_pi x,fun _ _ _ => rfl⟩
  obtain ⟨G,cg,vg⟩ := get ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp S)
    ⟨fun _ _ _ => rfl,fun _ _ y => cos_add_two_pi y⟩
    ⟨fun _ _ _ => rfl,fun _ _ y => sin_add_two_pi y⟩
  refine ⟨F,G,cf,cg,?_⟩
  intro B W w ref
  rw [chart_physical cq inj ref,chart_physical cq inj ref,vf W w,vg W w]
  change (∫ p in cutBox 1, (W p).2.1) = _ ∧ (∫ p in cutBox 1, (W p).2.2) = _
  rw [(box_order w.cw.snd.fst).1,(box_order w.cw.snd.snd).2]
  change (∫ x in Icc 0 (2*π), firstCut 1 W x) = _ ∧ (∫ y in Icc 0 (2*π), secondCut 1 W y) = _
  rw [setIntegral_congr_fun measurableSet_Icc w.cuts.1,
    setIntegral_congr_fun measurableSet_Icc w.cuts.2]
  simp [Real.volume_real_Icc,smul_eq_mul,pi_pos.le]

end Persist

end PlasmaLean.Circular.Construction.Flow
