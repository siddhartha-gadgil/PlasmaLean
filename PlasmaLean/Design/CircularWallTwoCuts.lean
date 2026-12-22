/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAngularTest
public import PlasmaLean.Design.CircularWallCutContinuity

/-! # Each angular flux is determined by its value on one cut -/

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

def firstCut (h : ℝ) (W : BoxPoint → BoxPoint) (x : ℝ) :=
  ∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), (W (r,x,y)).2.1

def secondCut (h : ℝ) (W : BoxPoint → BoxPoint) (y : ℝ) :=
  ∫ r in Icc 0 h, ∫ x in Icc (0:ℝ) (2*π), (W (r,x,y)).2.2

def TwoCuts (h : ℝ) (W Z : BoxPoint → BoxPoint) :=
  firstCut h W 0 = firstCut h Z 0 ∧ secondCut h W 0 = secondCut h Z 0

theorem BoxFlux.cuts {h : ℝ} {W : BoxPoint → BoxPoint} (w : BoxFlux h W) :
    (∀ x ∈ Icc 0 (2*π), firstCut h W x = firstCut h W 0) ∧
    (∀ y ∈ Icc 0 (2*π), secondCut h W y = secondCut h W 0) := by
  constructor
  · apply cut_variance (cut_continuity w.cw.snd.fst).1
    intro g cg l r z
    have c : ContinuousOn (fun p : BoxPoint => g p.2.1 * (W p).2.1) (cutBox h) :=
      (cg.comp (s := cutBox h) continuous_snd.fst.continuousOn (fun _ hp => hp.2.1)).mul w.cw.snd.fst
    have e := (w.angular_test cg l r z).1
    rw [(box_order c).1] at e
    simpa only [integral_const_mul] using e
  · apply cut_variance (cut_continuity w.cw.snd.snd).2
    intro g cg l r z
    have c : ContinuousOn (fun p : BoxPoint => g p.2.2 * (W p).2.2) (cutBox h) :=
      (cg.comp (s := cutBox h) continuous_snd.snd.continuousOn (fun _ hp => hp.2.2)).mul w.cw.snd.snd
    have e := (w.angular_test cg l r z).2
    rw [(box_order c).2] at e
    simpa only [integral_const_mul] using e

theorem TwoCuts.all {h : ℝ} {W Z : BoxPoint → BoxPoint} (t : TwoCuts h W Z)
    (w : BoxFlux h W) (z : BoxFlux h Z) : SameCuts h W Z :=
  ⟨fun x hx => (w.cuts.1 x hx).trans (t.1.trans (z.cuts.1 x hx).symm),
   fun x hx => (w.cuts.2 x hx).trans (t.2.trans (z.cuts.2 x hx).symm)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
