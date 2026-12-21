/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitBase
public import PlasmaLean.Design.CircularSlitSeed
public import PlasmaLean.Design.CircularSlitLabels

/-! # Real surface equations with periodic analytic extensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure Surface (g : MetricData) (ω : ℝ) where
  reg : g.Regular
  f : ComplexMetric
  ext : f.Extends g
  per : f.Periodic
  hol : ∀ z, ∀ F ∈ ({f.a,f.b,f.c,f.e} : Set Angular),
    ∀ᶠ y in 𝓝 (embedPoint z), DifferentiableAt ℂ F y
  l : Labels
  s : ℝ
  hs : 0 < s
  smooth : l.Smooth s
  re : l.real
  id : l.X = Prod.fst
  zero : l.b = 0
  p : Label
  q : Label
  w : ∀ z, (l.state (embedPoint z)).2.2.2.2 = (p z:ℂ)
  y : ∀ z, (l.state (embedPoint z)).2.2.2.1 = (q z:ℂ)
  en : ∀ z, g.energy z (p z) (q z) = g.e z
  az : ∀ z, 0 < g.b z*p z + g.c z*q z
  vel : ∀ z, g.a z*p z + g.b z*q z = ω*(g.b z*p z + g.c z*q z)

namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

theorem x (z : Angles) : (a.l.state z).1 = z.1 := by
  simp [Labels.state,readState,a.id]

theorem j (z : Angles) : (a.l.state z).2.2.1 = 1 := by
  simp [Labels.state,readState,a.id,hasFDerivAt_fst.fderiv]

theorem u (z : Angles) : (a.l.state z).2.1 = 0 := by
  simp [Labels.state,readState,a.id,hasFDerivAt_fst.fderiv]

theorem disc (z : ℝ × ℝ) : 0 < g.disc 0 z (a.p z) := by
  have he : g.energy z (a.p z) (a.q z) = g.level 0 z := by
    simpa [MetricData.level] using a.en z
  exact (g.branch_of_energy (a.reg.pos z) he (a.az z)).2.1

end Surface

end PlasmaLean.Circular.CoilControl.Newton
