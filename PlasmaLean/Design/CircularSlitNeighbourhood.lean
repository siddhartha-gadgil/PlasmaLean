/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSurface
public import PlasmaLean.Design.CircularSlitCell
public import PlasmaLean.Design.CircularSlitCompact
public import PlasmaLean.Design.CircularSlitInterior
public import PlasmaLean.Design.CircularSlitCover

/-! # A uniform complex neighbourhood of the surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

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

end Surface

end PlasmaLean.Circular.CoilControl.Newton
