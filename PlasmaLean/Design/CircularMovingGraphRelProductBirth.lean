/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLedger
public import PlasmaLean.Design.CircularMovingGraphRelIsotropic


/-! # Momenta emitted from an incident pair and direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

def outAlpha (θ : ℝ) (p : Space × Space) (ω : Direction) : Space :=
  let f := Collision.labFrame (momenta θ p)
  let w := Collision.kstar f.W • (ω : Space)
  f.momentum (Collision.h f.W) w

def outNeutron (θ : ℝ) (p : Space × Space) (ω : Direction) : Space :=
  let f := Collision.labFrame (momenta θ p)
  let w := Collision.kstar f.W • (ω : Space)
  f.momentum (f.W - Collision.h f.W) (-w)

theorem outAlpha_measurable (θ : ℝ) : Measurable (Function.uncurry (outAlpha θ)) := by
  unfold Function.uncurry outAlpha Collision.Frame.momentum Collision.Frame.coeff Collision.Frame.shift
    Collision.labFrame Collision.Frame.fromLab momenta scaled Collision.H Collision.kstar Collision.h
  dsimp only
  fun_prop

theorem outNeutron_measurable (θ : ℝ) : Measurable (Function.uncurry (outNeutron θ)) := by
  unfold Function.uncurry outNeutron Collision.Frame.momentum Collision.Frame.coeff Collision.Frame.shift
    Collision.labFrame Collision.Frame.fromLab momenta scaled Collision.H Collision.kstar Collision.h
  dsimp only
  fun_prop

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
