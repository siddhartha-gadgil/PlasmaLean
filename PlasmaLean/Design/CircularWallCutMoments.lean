/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSplitForm
public import PlasmaLean.Design.CircularWallChartPhysical

/-! # All closed test integrals are fixed by the two scalar cuts -/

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

theorem ClosedTest.chart_eq {D : Set Space} {Y : Space → Space} (c : ClosedTest D Y)
    {Q : BoxPoint → Space} (cq : ContDiff ℝ 1 Q) (ang : Angles Q) (sub : MapsTo Q (cutBox 1) D)
    {W Z : BoxPoint → BoxPoint} (w : BoxFlux 1 W) (z : BoxFlux 1 Z) (cuts : TwoCuts 1 W Z) :
    chartPair 1 Y Q W = chartPair 1 Y Q Z := by
  obtain ⟨u,b,k,pu,cu,du⟩ := c.split cq ang sub
  have val (V : BoxPoint → BoxPoint) (v : BoxFlux 1 V) :
      chartPair 1 Y Q V = ∫ p in cutBox 1, b*(V p).2.1 + k*(V p).2.2 := by
    have cont : ContinuousOn (fderiv ℝ u) (cutBox 1) :=
      fun p hp => ((cu p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
    have cc : ContinuousOn (fun p => b*(V p).2.1 + k*(V p).2.2) (cutBox 1) :=
      (continuousOn_const.mul v.cw.snd.fst).add (continuousOn_const.mul v.cw.snd.snd)
    unfold chartPair
    calc
      _ = ∫ p in cutBox 1, fderiv ℝ u p (V p) + (b*(V p).2.1 + k*(V p).2.2) :=
        setIntegral_congr_fun (compact_cutBox 1).measurableSet fun p hp => du p hp _
      _ = _ := by
        rw [integral_add ((cont.clm_apply v.cw).integrableOn_compact (compact_cutBox 1))
          (cc.integrableOn_compact (compact_cutBox 1)),v.test u pu cu,zero_add]
  rw [val W w,val Z z]
  exact (cuts.all w z).integral w.cw z.cw b k

theorem TwoCuts.moments {Q : BoxPoint → Space} (cq : ContDiff ℝ 1 Q)
    (ang : Angles Q) (inj : InjOn Q (openCell 1)) {B V : Space → Space}
    {W Z : BoxPoint → BoxPoint} (w : BoxFlux 1 W) (z : BoxFlux 1 Z) (cuts : TwoCuts 1 W Z)
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ Q p (W p) = boxJac cartEquiv Q p • B (Q p))
    (mov : ∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • V (Q p)) :
    Moments (Q '' cutBox 1) B V := by
  intro Y c
  rw [chart_physical cq inj mov,chart_physical cq inj ref]
  exact (c.chart_eq cq ang (mapsTo_image _ _) w z cuts).symm

theorem LeastShell.compare_cuts {Q : BoxPoint → Space} (cq : ContDiff ℝ 1 Q)
    (ang : Angles Q) (inj : InjOn Q (openCell 1)) {B V : Space → Space}
    {W Z : BoxPoint → BoxPoint} (w : BoxFlux 1 W) (z : BoxFlux 1 Z) (cuts : TwoCuts 1 W Z)
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ Q p (W p) = boxJac cartEquiv Q p • B (Q p))
    (mov : ∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • V (Q p))
    (cv : ContinuousOn V (Q '' cutBox 1)) {v : ShellL2 (Q '' cutBox 1)}
    (a : LeastShell (Q '' cutBox 1) B v) :
    (∫ x in Q '' cutBox 1, ‖V x‖^2) = (∫ x in Q '' cutBox 1, ‖v x‖^2) +
      ∫ x in Q '' cutBox 1, ‖V x - v x‖^2 := by
  have m := cuts.moments cq ang inj w z ref mov
  have h : LeastShell (Q '' cutBox 1) V v := by
    refine ⟨fun F hf => (a.1 F hf).trans (m F hf).symm,a.2.1,?_⟩
    intro u hu
    exact a.2.2 u (fun F hf => (hu F hf).trans (m F hf))
  exact h.excess ((compact_cutBox 1).image cq.continuous) cv

end Persist

end PlasmaLean.Circular.Construction.Flow
