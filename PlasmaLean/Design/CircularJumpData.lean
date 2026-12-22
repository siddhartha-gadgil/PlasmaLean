/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpLift

/-! # Surface equations for a prescribed initial poloidal circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure AffineSurface (g : MetricData) (ω β : ℝ) where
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
  period : l.b = β
  p : Label
  q : Label
  w : ∀ z, (l.state (embedPoint z)).2.2.2.2 = (p z:ℂ)
  y : ∀ z, (l.state (embedPoint z)).2.2.2.1 = (q z:ℂ)
  en : ∀ z, g.energy z (p z) (q z) = g.e z
  az : ∀ z, 0 < g.b z*p z + g.c z*q z
  vel : ∀ z, g.a z*p z + g.b z*q z = ω*(g.b z*p z + g.c z*q z)

namespace AffineSurface
variable {g : MetricData} {ω β : ℝ} (a : AffineSurface g ω β)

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

theorem controls :
    ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ a.s ∧ ∀ t : ℂ, ‖t‖ ≤ r → ∀ z ∈ strip r,
      ∀ v, dist v (a.l.state z) ≤ r → (t,z,v) ∈ interior (a.f.region ω n) := by
  have cv (z) : ∃ n, ((0:ℂ),embedPoint z,a.l.state (embedPoint z)) ∈
      interior (a.f.region ω n) := by
    obtain ⟨good,pos⟩ := ComplexMetric.base a.ext a.reg (z := z) (a.x _) (a.j _)
      (a.w z) (a.disc z) (a.hol z)
    exact ComplexMetric.cover ω good (by rw [a.j]; norm_num) pos
  obtain ⟨n,r,pr,cell⟩ := uniform_strip (U := fun n => interior (a.f.region ω n))
    (fun _ => isOpen_interior) ComplexMetric.region_mono a.l.state
    (fun z _ => a.smooth.continuous_state (by simp [strip,embedPoint,a.hs])) (fun z _ => cv z)
  have le : min r a.s ≤ r := min_le_left _ _
  have small : min r a.s ≤ a.s := min_le_right _ _
  refine ⟨n,min r a.s,lt_min pr a.hs,small,?_⟩
  intro t ht
  exact cell_extend (P := fun z v => (t,z,v) ∈ interior (a.f.region ω n))
    a.smooth (a.per.interior_control ω n t) small (fun z hz mem v hv =>
      cell t (ht.trans le) z (smaller le hz) mem v (hv.trans le))

end AffineSurface

end PlasmaLean.Circular.CoilControl.Newton
