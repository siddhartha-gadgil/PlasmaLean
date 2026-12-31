/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezePanelBuilder

/-! # Kinetic envelopes on all 2368 panels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.WallPhysical.Fast.Charged.Panel
open PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Rel.Kernel

/-- The rate per relative keV and the kinetic excess per relative keV are
certified separately over every widened energy panel. -/
theorem envelope {i : ℕ} (g : i ∈ grid) :
    upper i ≤ 0.25924 * left i ∧
    upper i * (60.86 + 0.2036 * left i) ≤ 18.947 * left i := by
  have c : Cover 256 2624 := by charged_panel_cert 256 2624
  obtain ⟨p,h⟩ := c i g
  exact entry_sound g h

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.WallPhysical.Fast.Charged.Panel
