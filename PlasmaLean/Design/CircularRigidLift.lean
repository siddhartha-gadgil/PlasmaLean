/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidTwist
public import PlasmaLean.Design.CircularRigidNear
public import PlasmaLean.Design.CircularRigidDerivative

/-! # The finite section carries a twist chart and a continuous degree-one lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {p : Poly} {F : Flow p (2*π)} {A B τ s r : ℝ} {Z : ℝ → Plane}

def NearShift (τ s : ℝ) :=
  ∀ E : Plane → Plane, SmallError 2 |τ| 1 5 E → ∀ r, GoodFrequency τ s r →
    ∀ x I, I ∈ Icc (1:ℝ) 5 → |(twistStep τ s E (x,I)).1 - x - shift τ s r| < 2*π

namespace SectionLift
variable (l : SectionLift F A B τ s Z)

def asChart (ha : 0 < A) (hb : 0 < B) (ht : τ ≠ 0) (hs : s ≠ 0)
    (near : NearShift τ s) (freq : GoodFrequency τ s r) :
    TwistChart F.returnMap (shift τ s r) := by
  let T := twistStep τ s l.E
  have act (x I : ℝ) (hi : I ∈ Icc (1:ℝ) 5) :
      F.returnMap (l.e.symm (s • polarPoint A B (x,I))) =
        l.e.symm (s • polarPoint A B (T (x,I))) := by
    obtain ⟨_,mem,_,eq⟩ := l.rep (x,I) hi
    exact (l.e.left_inv mem).symm.trans (congrArg l.e.symm eq)
  obtain ⟨cont,tw⟩ := twist_derivative ht hs l.sm
  refine ⟨fun z => l.e.symm (s • polarPoint A B z),T,1,5,cont,act,?_,
    near l.E l.sm r freq,tw⟩
  intro x I y J hi hj eq
  obtain ⟨_,mem,pos,chart⟩ := l.rep (x,I) hi
  have tgt : s • polarPoint A B (T (x,I)) ∈ l.e.target := chart ▸ l.e.map_source mem
  exact chart_angle_eq ha hb hs pos (zero_lt_one.trans_le hj.1) tgt (l.rep (y,J) hj).1 eq

def lift (ha : 0 < A) (hb : 0 < B) (ht : τ ≠ 0) (hs : s ≠ 0)
    (near : NearShift τ s) (freq : GoodFrequency τ s r) :
    (l.asChart ha hb ht hs near freq).Lift Z :=
  ⟨l.X,l.I,l.cx,l.ci,l.degree,l.inside,l.chart⟩

end SectionLift

end PlasmaLean.Circular.Construction.Flow
