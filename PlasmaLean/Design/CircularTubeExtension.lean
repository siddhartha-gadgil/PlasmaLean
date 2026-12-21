/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeLocal
public import PlasmaLean.Design.CircularTubeCover
public import PlasmaLean.Design.CircularTubePeriod

/-! # Uniform bounds from analytic germs along one invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
  {P : Angles → Angles} {q : Angles → ℂ}

structure Extension {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)
    (P : Angles → Angles) (q : Angles → ℂ) : Prop where
  agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x)
  pos : ∀ x : Plane, x.2 ∈ Ioo 1 5 → 0 < (q (embedPoint x)).re ∧ (q (embedPoint x)).im = 0
  ret : ∀ a, P (a+((2*π,0):Angles)) = P a + ((2*π,0):Angles)
  den : Function.Periodic q ((2*π,0):Angles)
  ap : ∀ t, AnalyticAt ℂ P (embedPoint (g.X t))
  aq : ∀ t, AnalyticAt ℂ q (embedPoint (g.X t))
  law : ∀ t, ∀ᶠ z in 𝓝 (embedPoint (g.X t)), (fderiv ℂ P z).det * q z = q (P z)

theorem Extension.cover (h : Extension g P q) (input : CircleInput τ s r E) :
    ∃ D B : ℝ, 0 < D ∧ ∀ t, ∀ z ∈ Metric.closedBall (embedPoint (g.X t)) D, Patch P q z B := by
  refine cover_patch (fun t => embedPoint (g.X t)) ?_ ?_ (Patch.periodic h.ret h.den) ?_
  · have cg := g.smooth.continuous
    exact (Complex.continuous_ofReal.comp cg.fst).prodMk (Complex.continuous_ofReal.comp cg.snd)
  · intro t
    rw [g.X_add]
    simp [embedPoint,Prod.mk_add_mk]
  · intro t
    apply local_patch (h.ap t) (h.aq t) _ (h.law t)
    have p := (h.pos (g.X t) (g.interior input.2.2.1 t)).1
    intro eq
    simp [eq] at p

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
